//! Strict input shell. Reject duplicates before deserializing; retain large
//! integer tokens with the same serde_json feature as the linked B1.5 core.
use serde::de::{self, Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};
use serde_json::{Map, Number, Value};
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::fmt;

pub type Result<T> = std::result::Result<T, &'static str>;
pub type Object = Map<String, Value>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnknownFieldDiagnostic {
    pub field: String,
    pub accepted: Vec<String>,
}

thread_local! {
    static LAST_UNKNOWN_FIELD: RefCell<Option<UnknownFieldDiagnostic>> = const { RefCell::new(None) };
}

thread_local! {
    static REFUSAL_FACTS: RefCell<Option<(&'static str, Value)>> = const { RefCell::new(None) };
}

/// Machine-readable facts behind a typed refusal (for example the figures a
/// budget refusal compares); attached to the reply only for that reason.
pub fn record_refusal_facts(reason: &'static str, facts: Value) {
    REFUSAL_FACTS.with(|cell| *cell.borrow_mut() = Some((reason, facts)));
}

pub fn take_refusal_facts(reason: &str) -> Option<Value> {
    REFUSAL_FACTS.with(|cell| {
        let taken = cell.borrow_mut().take();
        taken.filter(|(r, _)| *r == reason).map(|(_, f)| f)
    })
}

pub fn clear_last_unknown_field() {
    LAST_UNKNOWN_FIELD.with(|cell| {
        *cell.borrow_mut() = None;
    });
}

pub fn record_unknown_field(field: impl Into<String>, accepted: &[&str]) {
    let mut sorted: Vec<String> = accepted.iter().map(|s| (*s).to_string()).collect();
    sorted.sort();
    sorted.dedup();
    LAST_UNKNOWN_FIELD.with(|cell| {
        *cell.borrow_mut() = Some(UnknownFieldDiagnostic {
            field: field.into(),
            accepted: sorted,
        });
    });
}

pub fn take_last_unknown_field() -> Option<UnknownFieldDiagnostic> {
    LAST_UNKNOWN_FIELD.with(|cell| cell.borrow_mut().take())
}

pub fn format_unknown_field_detail(diag: &UnknownFieldDiagnostic) -> String {
    format!(
        "unknown field `{}`; accepted fields: [{}]",
        diag.field,
        diag.accepted.join(", ")
    )
}

/// Inspect a JSON object against `accepted` and record the first (lexicographically smallest)
/// offending unknown field if none was already recorded.
pub fn record_unknown_key_from_object(v: &Value, accepted: &[&str]) {
    let has_existing = LAST_UNKNOWN_FIELD.with(|cell| cell.borrow().is_some());
    if has_existing {
        return;
    }
    let Some(obj) = v.as_object() else {
        return;
    };
    let mut bad: Option<&str> = None;
    for k in obj.keys() {
        if !accepted.contains(&k.as_str()) {
            bad = match bad {
                None => Some(k.as_str()),
                Some(prev) if k.as_str() < prev => Some(k.as_str()),
                Some(prev) => Some(prev),
            };
        }
    }
    if let Some(unknown) = bad {
        record_unknown_field(unknown, accepted);
    }
}

/// Attach `detail`, `unknown_field`, and `accepted_fields` to a refused JSON reply when
/// an unknown-field diagnostic was recorded, without altering `reason`/`code`.
pub fn attach_unknown_field_diagnostic(reply: &mut Value) {
    let Some(diag) = take_last_unknown_field() else {
        return;
    };
    let Some(obj) = reply.as_object_mut() else {
        return;
    };
    if obj.get("ok") != Some(&Value::Bool(false)) {
        return;
    }
    let reason = obj.get("reason").and_then(Value::as_str).unwrap_or("");
    if matches!(reason, "unknown_field" | "unknown_method_field" | "schema") {
        let detail = format_unknown_field_detail(&diag);
        obj.entry("detail".to_string())
            .or_insert_with(|| serde_json::json!(detail));
        obj.entry("unknown_field".to_string())
            .or_insert_with(|| serde_json::json!(diag.field));
        obj.entry("accepted_fields".to_string())
            .or_insert_with(|| serde_json::json!(diag.accepted));
    }
}

/// Catalog overlay JSON uniqueness visitor: rejects duplicate object keys at every nesting
/// level while permitting display floats inside `prices` and explicit `null` fields (e.g. `parent`).
struct CatalogUnique;
impl<'de> Visitor<'de> for CatalogUnique {
    type Value = ();
    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("duplicate-free catalog JSON")
    }
    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> std::result::Result<(), A::Error> {
        let mut seen = BTreeSet::new();
        while let Some(key) = map.next_key::<String>()? {
            if !seen.insert(key) {
                return Err(de::Error::custom("duplicate field"));
            }
            map.next_value::<CatalogUnique>()?;
        }
        Ok(())
    }
    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> std::result::Result<(), A::Error> {
        while seq.next_element::<CatalogUnique>()?.is_some() {}
        Ok(())
    }
    fn visit_str<E: de::Error>(self, _: &str) -> std::result::Result<(), E> {
        Ok(())
    }
    fn visit_u64<E: de::Error>(self, _: u64) -> std::result::Result<(), E> {
        Ok(())
    }
    fn visit_i64<E: de::Error>(self, _: i64) -> std::result::Result<(), E> {
        Ok(())
    }
    fn visit_f64<E: de::Error>(self, _: f64) -> std::result::Result<(), E> {
        Ok(())
    }
    fn visit_bool<E: de::Error>(self, _: bool) -> std::result::Result<(), E> {
        Ok(())
    }
    fn visit_unit<E: de::Error>(self) -> std::result::Result<(), E> {
        Ok(())
    }
}
impl<'de> Deserialize<'de> for CatalogUnique {
    fn deserialize<D: Deserializer<'de>>(de: D) -> std::result::Result<Self, D::Error> {
        de.deserialize_any(CatalogUnique)?;
        Ok(CatalogUnique)
    }
}

/// Pre-scan `--catalog` overlay JSON bytes: enforces bounded depth, rejects duplicate keys
/// (including unicode-escaped duplicates), and rejects `$serde_json::private::*` keys while allowing
/// display floats inside `prices`.
pub fn precheck_catalog_json(raw: &[u8]) -> Result<()> {
    const MAX_CATALOG_BYTES: u64 = 64 * 1024 * 1024;
    precheck_bounded_json_with_limits(raw, MAX_CATALOG_BYTES, MAX_JSON_DEPTH, false)
        .map_err(|(e, _)| e)?;
    serde_json::from_slice::<CatalogUnique>(raw).map_err(|_| "invalid_or_duplicate_json")?;
    if raw.contains(&b'$') || raw.contains(&b'\\') {
        reject_private_keys(raw)?;
    }
    Ok(())
}

const MAX_JSON_BYTES: u64 = 17 * 1024 * 1024;
const MAX_JSON_DEPTH: u64 = 256;
const MAX_DECLARATIVE_JSON_BYTES: u64 = 1_048_576;
const MAX_DECLARATIVE_JSON_DEPTH: u64 = 64;

fn precheck_bounded_json_with_limits<'a>(
    raw: &'a [u8],
    max_bytes: u64,
    max_depth: u64,
    enforce_int_only: bool,
) -> std::result::Result<(), (&'static str, Option<&'a [u8]>)> {
    if !order_finding_s5::codec_frame_bounds_ok(raw.len() as u64, max_bytes, 0, max_depth) {
        return Err(("invalid_or_duplicate_json", None));
    }
    let mut i = 0usize;
    let mut depth = 0u64;
    let mut last_key: Option<&'a [u8]> = None;
    while i < raw.len() {
        let b = raw[i];
        if order_finding_s5::codec_rfc_ws(b) {
            i += 1;
            continue;
        }
        match b {
            b'"' => {
                let s_start = i + 1;
                i += 1;
                let mut s_end = i;
                while i < raw.len() {
                    if raw[i] == b'\\' {
                        i = i.saturating_add(2);
                    } else if raw[i] == b'"' {
                        s_end = i;
                        i += 1;
                        break;
                    } else {
                        i += 1;
                    }
                }
                let mut j = i;
                while j < raw.len() && order_finding_s5::codec_rfc_ws(raw[j]) {
                    j += 1;
                }
                if j < raw.len() && raw[j] == b':' {
                    last_key = Some(&raw[s_start..s_end]);
                }
            }
            b'{' | b'[' => {
                depth += 1;
                if !order_finding_s5::codec_frame_bounds_ok(
                    raw.len() as u64,
                    max_bytes,
                    depth,
                    max_depth,
                ) {
                    return Err(("invalid_or_duplicate_json", last_key));
                }
                i += 1;
            }
            b'}' | b']' => {
                if depth == 0 {
                    return Err(("invalid_or_duplicate_json", last_key));
                }
                depth -= 1;
                i += 1;
            }
            b'-' | b'0'..=b'9' => {
                let tok_start = i;
                while i < raw.len()
                    && !order_finding_s5::codec_rfc_ws(raw[i])
                    && !matches!(raw[i], b',' | b'}' | b']')
                {
                    if enforce_int_only && !order_finding_s5::codec_number_byte_int_only(raw[i]) {
                        return Err(("invalid_or_duplicate_json", last_key));
                    }
                    i += 1;
                }
                if enforce_int_only && &raw[tok_start..i] == b"-0" {
                    return Err(("invalid_or_duplicate_json", last_key));
                }
            }
            _ => {
                i += 1;
            }
        }
    }
    Ok(())
}

fn precheck_bounded_json<'a>(
    raw: &'a [u8],
    enforce_int_only: bool,
) -> std::result::Result<(), (&'static str, Option<&'a [u8]>)> {
    precheck_bounded_json_with_limits(raw, MAX_JSON_BYTES, MAX_JSON_DEPTH, enforce_int_only)
}

fn parse_hex4(bytes: &[u8], pos: usize) -> Result<u16> {
    if pos + 4 > bytes.len() {
        return Err("invalid_or_duplicate_json");
    }
    let mut v = 0u16;
    for &b in &bytes[pos..pos + 4] {
        let d = match b {
            b'0'..=b'9' => (b - b'0') as u16,
            b'a'..=b'f' => (b - b'a' + 10) as u16,
            b'A'..=b'F' => (b - b'A' + 10) as u16,
            _ => return Err("invalid_or_duplicate_json"),
        };
        v = (v << 4) | d;
    }
    Ok(v)
}

fn parse_json_string(text: &str, bytes: &[u8], pos: &mut usize) -> Result<String> {
    if bytes.get(*pos) != Some(&b'"') {
        return Err("invalid_or_duplicate_json");
    }
    *pos += 1;
    let mut out = String::new();
    let mut chunk_start = *pos;
    while *pos < bytes.len() {
        let b = bytes[*pos];
        if b == b'"' {
            out.push_str(&text[chunk_start..*pos]);
            *pos += 1;
            return Ok(out);
        }
        if b < 0x20 {
            return Err("invalid_or_duplicate_json");
        }
        if b == b'\\' {
            out.push_str(&text[chunk_start..*pos]);
            *pos += 1;
            let esc = *bytes.get(*pos).ok_or("invalid_or_duplicate_json")?;
            *pos += 1;
            match esc {
                b'"' => out.push('"'),
                b'\\' => out.push('\\'),
                b'/' => out.push('/'),
                b'b' => out.push('\u{0008}'),
                b'f' => out.push('\u{000C}'),
                b'n' => out.push('\n'),
                b'r' => out.push('\r'),
                b't' => out.push('\t'),
                b'u' => {
                    let u1 = parse_hex4(bytes, *pos)?;
                    *pos += 4;
                    if (0xD800..=0xDBFF).contains(&u1) {
                        if bytes.get(*pos) != Some(&b'\\') || bytes.get(*pos + 1) != Some(&b'u') {
                            return Err("invalid_or_duplicate_json");
                        }
                        *pos += 2;
                        let u2 = parse_hex4(bytes, *pos)?;
                        *pos += 4;
                        if !(0xDC00..=0xDFFF).contains(&u2) {
                            return Err("invalid_or_duplicate_json");
                        }
                        let cp = 0x10000u32 + (((u1 as u32 - 0xD800) << 10) | (u2 as u32 - 0xDC00));
                        let ch = char::from_u32(cp).ok_or("invalid_or_duplicate_json")?;
                        out.push(ch);
                    } else if (0xDC00..=0xDFFF).contains(&u1) {
                        return Err("invalid_or_duplicate_json");
                    } else {
                        let ch = char::from_u32(u1 as u32).ok_or("invalid_or_duplicate_json")?;
                        out.push(ch);
                    }
                }
                _ => return Err("invalid_or_duplicate_json"),
            }
            chunk_start = *pos;
        } else {
            *pos += 1;
        }
    }
    Err("invalid_or_duplicate_json")
}

fn parse_strict_int(text: &str, bytes: &[u8], pos: &mut usize) -> Result<Value> {
    let start = *pos;
    let neg = bytes.get(*pos) == Some(&b'-');
    if neg {
        *pos += 1;
    }
    let first = *bytes.get(*pos).ok_or("invalid_or_duplicate_json")?;
    match first {
        b'0' => {
            *pos += 1;
            if bytes.get(*pos).is_some_and(u8::is_ascii_digit) {
                return Err("invalid_or_duplicate_json");
            }
        }
        b'1'..=b'9' => {
            *pos += 1;
            while bytes.get(*pos).is_some_and(u8::is_ascii_digit) {
                *pos += 1;
            }
        }
        _ => return Err("invalid_or_duplicate_json"),
    }
    if matches!(bytes.get(*pos), Some(b'.' | b'e' | b'E')) {
        return Err("invalid_or_duplicate_json");
    }
    let tok = &text[start..*pos];
    if tok == "-0" || tok.len() > forshor_schema::geometry::limits::MAX_INT_TOKEN_DIGITS {
        return Err("invalid_or_duplicate_json");
    }
    // Retain arbitrary-precision integer tokens (e.g. `inv_cert` `i128` / large `points`)
    // identically to `serde_json` `arbitrary_precision` at zero recursion depth!
    let num: Number = serde_json::from_str(tok).map_err(|_| "invalid_or_duplicate_json")?;
    Ok(Value::Number(num))
}

/// 100% iterative strict RFC-8259 integer-only JSON parser supporting `depth <= max_depth`
/// (up to `MAX_JSON_DEPTH = 256` without hitting `serde_json`'s hardcoded 128-level recursion cap),
/// rejecting duplicate keys, `$serde_json::private::*` keys, floats, `-0`, out-of-range integers,
/// and non-`"control"` `null`s in a single stack-free pass.
fn parse_strict_value_iterative(raw: &[u8], max_depth: usize) -> Result<Value> {
    enum Container {
        Obj {
            map: Map<String, Value>,
            pending_key: Option<String>,
        },
        Arr(Vec<Value>),
    }
    let text = std::str::from_utf8(raw).map_err(|_| "invalid_or_duplicate_json")?;
    let bytes = text.as_bytes();
    let mut pos = 0usize;
    let skip_ws = |p: &mut usize| {
        while *p < bytes.len() && order_finding_s5::codec_rfc_ws(bytes[*p]) {
            *p += 1;
        }
    };
    let mut stack: Vec<Container> = Vec::new();
    loop {
        skip_ws(&mut pos);
        let b = *bytes.get(pos).ok_or("invalid_or_duplicate_json")?;
        let mut completed: Option<Value> = None;
        match b {
            b'{' => {
                if stack.len() + 1 > max_depth {
                    return Err("invalid_or_duplicate_json");
                }
                pos += 1;
                skip_ws(&mut pos);
                if bytes.get(pos) == Some(&b'}') {
                    pos += 1;
                    completed = Some(Value::Object(Map::new()));
                } else {
                    let key = parse_json_string(text, bytes, &mut pos)?;
                    if key.starts_with("$serde_json::private::") {
                        return Err("reserved_json_key");
                    }
                    skip_ws(&mut pos);
                    if bytes.get(pos) != Some(&b':') {
                        return Err("invalid_or_duplicate_json");
                    }
                    pos += 1;
                    stack.push(Container::Obj {
                        map: Map::new(),
                        pending_key: Some(key),
                    });
                }
            }
            b'[' => {
                if stack.len() + 1 > max_depth {
                    return Err("invalid_or_duplicate_json");
                }
                pos += 1;
                skip_ws(&mut pos);
                if bytes.get(pos) == Some(&b']') {
                    pos += 1;
                    completed = Some(Value::Array(Vec::new()));
                } else {
                    stack.push(Container::Arr(Vec::new()));
                }
            }
            b'"' => {
                completed = Some(Value::String(parse_json_string(text, bytes, &mut pos)?));
            }
            b't' => {
                if bytes.get(pos..pos + 4) != Some(b"true") {
                    return Err("invalid_or_duplicate_json");
                }
                pos += 4;
                completed = Some(Value::Bool(true));
            }
            b'f' => {
                if bytes.get(pos..pos + 5) != Some(b"false") {
                    return Err("invalid_or_duplicate_json");
                }
                pos += 5;
                completed = Some(Value::Bool(false));
            }
            b'n' => {
                if bytes.get(pos..pos + 4) != Some(b"null") {
                    return Err("invalid_or_duplicate_json");
                }
                let allow_null = matches!(
                    stack.last(),
                    Some(Container::Obj {
                        pending_key: Some(k),
                        ..
                    }) if k == "control"
                );
                if !allow_null {
                    return Err("invalid_or_duplicate_json");
                }
                pos += 4;
                completed = Some(Value::Null);
            }
            b'-' | b'0'..=b'9' => {
                completed = Some(parse_strict_int(text, bytes, &mut pos)?);
            }
            _ => return Err("invalid_or_duplicate_json"),
        }

        while let Some(val) = completed.take() {
            match stack.last_mut() {
                None => {
                    skip_ws(&mut pos);
                    if pos != bytes.len() {
                        return Err("invalid_or_duplicate_json");
                    }
                    return Ok(val);
                }
                Some(Container::Arr(items)) => {
                    items.push(val);
                    skip_ws(&mut pos);
                    match bytes.get(pos) {
                        Some(&b',') => {
                            pos += 1;
                            break;
                        }
                        Some(&b']') => {
                            pos += 1;
                            if let Some(Container::Arr(done)) = stack.pop() {
                                completed = Some(Value::Array(done));
                            }
                        }
                        _ => return Err("invalid_or_duplicate_json"),
                    }
                }
                Some(Container::Obj { map, pending_key }) => {
                    let key = pending_key.take().ok_or("invalid_or_duplicate_json")?;
                    map.insert(key, val);
                    skip_ws(&mut pos);
                    match bytes.get(pos) {
                        Some(&b',') => {
                            pos += 1;
                            skip_ws(&mut pos);
                            let next_key = parse_json_string(text, bytes, &mut pos)?;
                            if next_key.starts_with("$serde_json::private::") {
                                return Err("reserved_json_key");
                            }
                            if map.contains_key(&next_key) {
                                return Err("invalid_or_duplicate_json");
                            }
                            skip_ws(&mut pos);
                            if bytes.get(pos) != Some(&b':') {
                                return Err("invalid_or_duplicate_json");
                            }
                            pos += 1;
                            *pending_key = Some(next_key);
                            break;
                        }
                        Some(&b'}') => {
                            pos += 1;
                            if let Some(Container::Obj { map: done, .. }) = stack.pop() {
                                completed = Some(Value::Object(done));
                            }
                        }
                        _ => return Err("invalid_or_duplicate_json"),
                    }
                }
            }
        }
    }
}

pub fn decode(raw: &[u8]) -> Result<Value> {
    precheck_bounded_json(raw, false).map_err(|(e, _)| e)?;
    // With arbitrary_precision, Value also recognizes serde's private number
    // map. Reject its spelling as a *source key* before conversion.
    if raw.contains(&b'$') || raw.contains(&b'\\') {
        reject_private_keys(raw)?;
    }
    // Enforce strict integer-only RFC-8259 scanning uniformly across ALL 15 boards
    // (rejecting floats and `-0` before returning any Value).
    precheck_bounded_json(raw, true).map_err(|(reason, _)| reason)?;
    let val = parse_strict_value_iterative(raw, MAX_JSON_DEPTH as usize)?;
    // Enforce uniform 1 MiB / depth-64 framing on `comp_plan` matching `ref_parser.py`.
    if val["board"].as_str() == Some("comp_plan") {
        if raw.len() as u64 > MAX_DECLARATIVE_JSON_BYTES {
            return Err("frame_oversized");
        }
        precheck_bounded_json_with_limits(
            raw,
            MAX_DECLARATIVE_JSON_BYTES,
            MAX_DECLARATIVE_JSON_DEPTH,
            true,
        )
        .map_err(|_| "depth_exceeded")?;
    }
    Ok(val)
}

pub const SUPPORTED_SUBMISSION_SCHEMA: &str = "forshor-rust.submission/v1";

/// Enforce optional top-level `schema_version` migration gate (`"forshor/v1"`, integer `1`,
/// or omitted default) and optional top-level submission wrapper
/// `"schema": "forshor-rust.submission/v1"` on `pp`, `ptp`, and `full` requests.
/// Unsupported versions, wrong/non-string `"schema"` values, or `"schema"` on non-challenge
/// boards fail closed.
pub fn validate_and_strip_schema_version(
    val: &mut Value,
) -> std::result::Result<(), Value> {
    let Some(obj) = val.as_object_mut() else {
        return Ok(());
    };
    if let Some(sv) = obj.remove("schema_version") {
        if let Err(refusal) = forshor_schema::check_schema_version_value(&sv) {
            return Err(serde_json::json!({
                "ok": false,
                "stage": "schema",
                "state": "refused",
                "reason": "unsupported_schema_version",
                "refusal": refusal,
            }));
        }
    }
    if matches!(
        obj.get("board").and_then(Value::as_str),
        Some("pp" | "ptp" | "full")
    ) {
        if let Some(sc) = obj.remove("schema") {
            if sc.as_str() != Some(SUPPORTED_SUBMISSION_SCHEMA) {
                let refusal = forshor_schema::Refusal::new(
                    "E:unsupported-submission-schema",
                    forshor_schema::RefusalClass::Rejection,
                    format!(
                        "unsupported_submission_schema: unsupported schema {} (supported: {})",
                        sc, SUPPORTED_SUBMISSION_SCHEMA
                    ),
                );
                return Err(serde_json::json!({
                    "ok": false,
                    "stage": "schema",
                    "state": "refused",
                    "reason": "unsupported_submission_schema",
                    "refusal": refusal,
                }));
            }
        }
    }
    Ok(())
}

fn reject_private_keys(mut rest: &[u8]) -> Result<()> {
    while let Some(i) = rest.iter().position(|c| *c == b'"') {
        let token = &rest[i..];
        let mut strings = serde_json::Deserializer::from_slice(token).into_iter::<String>();
        let text = strings.next().ok_or("schema")?.map_err(|_| "schema")?;
        rest = &token[strings.byte_offset()..];
        if text.starts_with("$serde_json::private::")
            && rest.iter().find(|&&c| !order_finding_s5::codec_rfc_ws(c)) == Some(&b':')
        {
            return Err("reserved_json_key");
        }
    }
    Ok(())
}

pub fn object<'a>(v: &'a Value, names: &[&str]) -> Result<&'a Object> {
    let obj = v.as_object().ok_or("object_required")?;
    let mut bad: Option<&str> = None;
    for k in obj.keys() {
        if !names.contains(&k.as_str()) {
            bad = match bad {
                None => Some(k.as_str()),
                Some(prev) if k.as_str() < prev => Some(k.as_str()),
                Some(prev) => Some(prev),
            };
        }
    }
    if let Some(unknown) = bad {
        record_unknown_field(unknown, names);
        return Err("unknown_field");
    }
    Ok(obj)
}

pub fn tag<'a>(obj: &'a Object, key: &str, default: &'a str) -> Result<&'a str> {
    match obj.get(key) {
        None => Ok(default),
        Some(val) => val.as_str().ok_or("string_required"),
    }
}

pub fn number(obj: &Object, key: &str, min: u32) -> Result<u32> {
    obj.get(key)
        .filter(|v| {
            v.as_number().is_some_and(|n| {
                n.as_str()
                    .bytes()
                    .all(|b| order_finding_s5::codec_number_byte_int_only(b))
            })
        })
        .and_then(Value::as_u64)
        .and_then(|v| u32::try_from(v).ok())
        .filter(|&v| v >= min)
        .ok_or("integer_range")
}

pub fn version(obj: &Object, schema: &str) -> Result<()> {
    if tag(obj, "schema", "")? != schema {
        return Err("schema_version");
    }
    Ok(())
}

fn is_strict_uint_str(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

#[allow(dead_code)]
fn is_strict_int_str(s: &str) -> bool {
    let digits = s.strip_prefix('-').unwrap_or(s);
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

/// Strictly parse an optional non-negative `u64` field. Rejects any present key with wrong JSON
/// type, negative integer, float/exponent syntax, or value exceeding `u64::MAX`.
pub fn opt_u64(obj: &Object, key: &str) -> Result<Option<u64>> {
    match obj.get(key) {
        None => Ok(None),
        Some(v) => v
            .as_number()
            .filter(|n| is_strict_uint_str(n.as_str()))
            .and_then(serde_json::Number::as_u64)
            .map(Some)
            .ok_or("invalid_u64_field"),
    }
}

#[allow(dead_code)]
/// Strictly parse an optional `u32` field (`u32::try_from`, never truncates `u64`).
pub fn opt_u32(obj: &Object, key: &str) -> Result<Option<u32>> {
    match opt_u64(obj, key)? {
        None => Ok(None),
        Some(v) => u32::try_from(v).map(Some).map_err(|_| "invalid_u32_field"),
    }
}

#[allow(dead_code)]
/// Strictly parse an optional signed `i64` integer field (rejects floats, non-numbers, overflow).
pub fn opt_i64(obj: &Object, key: &str) -> Result<Option<i64>> {
    match obj.get(key) {
        None => Ok(None),
        Some(v) => v
            .as_number()
            .filter(|n| is_strict_int_str(n.as_str()))
            .and_then(serde_json::Number::as_i64)
            .map(Some)
            .ok_or("invalid_i64_field"),
    }
}

#[allow(dead_code)]
/// Strictly parse an optional JSON boolean field (rejects `"true"`, integers, null, etc.).
pub fn opt_bool(obj: &Object, key: &str) -> Result<Option<bool>> {
    match obj.get(key) {
        None => Ok(None),
        Some(Value::Bool(b)) => Ok(Some(*b)),
        Some(_) => Err("invalid_bool_field"),
    }
}

/// Strictly parse an optional JSON string field.
pub fn opt_str<'a>(obj: &'a Object, key: &str) -> Result<Option<&'a str>> {
    match obj.get(key) {
        None => Ok(None),
        Some(Value::String(s)) => Ok(Some(s.as_str())),
        Some(_) => Err("invalid_string_field"),
    }
}

/// Strictly parse a standalone JSON value as non-negative `u64` (e.g. array element).
pub fn strict_u64_value(v: &Value) -> Result<u64> {
    v.as_number()
        .filter(|n| is_strict_uint_str(n.as_str()))
        .and_then(serde_json::Number::as_u64)
        .ok_or("invalid_u64_field")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uniform_int_only_prescan_rejects_floats_and_neg_zero_on_all_boards() {
        assert_eq!(decode(br#"{"board":"qft","width":4.0}"#), Err("invalid_or_duplicate_json"));
        assert_eq!(decode(br#"{"board":"qft","width":1e2}"#), Err("invalid_or_duplicate_json"));
        assert_eq!(decode(br#"{"board":"qft","width":-0}"#), Err("invalid_or_duplicate_json"));
        assert_eq!(
            decode(br#"{"board":"qft","width":{"$serde_json::private::Number":"13"}}"#),
            Err("reserved_json_key")
        );
        assert_eq!(
            decode(br#"{"board":"qft","width":{"\u0024serde_json::private::Number":"13"}}"#),
            Err("reserved_json_key")
        );
    }

    #[test]
    fn schema_version_gate_forshor_rust() {
        let mut ok_v1 = decode(br#"{"board":"qft","schema_version":"forshor/v1","width":4}"#).unwrap();
        assert!(validate_and_strip_schema_version(&mut ok_v1).is_ok());
        assert!(ok_v1.get("schema_version").is_none());

        let mut bad_v99 = decode(br#"{"board":"qft","schema_version":"forshor/v99","width":4}"#).unwrap();
        let err = validate_and_strip_schema_version(&mut bad_v99).unwrap_err();
        assert_eq!(err["ok"], false);
        assert_eq!(err["reason"], "unsupported_schema_version");
        assert_eq!(err["refusal"]["code"], "E:unsupported-schema-version");

        let mut bad_int = decode(br#"{"board":"qft","schema_version":99,"width":4}"#).unwrap();
        let err2 = validate_and_strip_schema_version(&mut bad_int).unwrap_err();
        assert_eq!(err2["refusal"]["code"], "E:unsupported-schema-version");
    }

    #[test]
    fn submission_schema_accept_and_strip_fail_closed() {
        for board in ["pp", "ptp", "full"] {
            let raw = format!(
                r#"{{"schema":"forshor-rust.submission/v1","board":"{board}","head":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}}"#
            );
            let mut val = decode(raw.as_bytes()).unwrap();
            assert!(validate_and_strip_schema_version(&mut val).is_ok());
            assert!(val.get("schema").is_none());
            assert_eq!(val["board"], board);
        }

        // Combined with schema_version: both stripped cleanly.
        let mut both = decode(
            br#"{"schema":"forshor-rust.submission/v1","schema_version":"forshor/v1","board":"pp","head":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}"#,
        )
        .unwrap();
        assert!(validate_and_strip_schema_version(&mut both).is_ok());
        assert!(both.get("schema").is_none());
        assert!(both.get("schema_version").is_none());

        // Negative controls: wrong string, empty string, non-string types on pp/ptp/full.
        for bad_raw in [
            br#"{"schema":"forshor-rust.submission/v2","board":"pp","head":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}"#.as_slice(),
            br#"{"schema":"","board":"ptp","head":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}"#.as_slice(),
            br#"{"schema":1,"board":"full","head":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}"#.as_slice(),
            br#"{"schema":true,"board":"pp","head":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}"#.as_slice(),
            br#"{"schema":{},"board":"pp","head":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}"#.as_slice(),
            br#"{"schema":[],"board":"ptp","head":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}"#.as_slice(),
        ] {
            let mut v = decode(bad_raw).unwrap();
            let err = validate_and_strip_schema_version(&mut v).unwrap_err();
            assert_eq!(err["ok"], false);
            assert_eq!(err["reason"], "unsupported_submission_schema");
            assert_eq!(err["refusal"]["code"], "E:unsupported-submission-schema");
        }

        // Non-challenge boards MUST NOT strip `"schema"` (downstream board rejects or checks its own schema).
        for board in ["qft", "cache_stats", "capabilities_v2", "comp_plan"] {
            let raw = format!(r#"{{"schema":"forshor-rust.submission/v1","board":"{board}"}}"#);
            let mut v = decode(raw.as_bytes()).unwrap();
            assert!(validate_and_strip_schema_version(&mut v).is_ok());
            assert_eq!(v["schema"], "forshor-rust.submission/v1");
        }
    }

    #[test]
    fn unknown_field_records_exact_offending_key_and_accepted_list() {
        clear_last_unknown_field();
        let val = decode(br#"{"board":"pp","bogus":1,"request":{}}"#).unwrap();
        assert_eq!(object(&val, &["board", "request", "submitted"]), Err("unknown_field"));
        let mut reply = serde_json::json!({
            "ok": false,
            "stage": "methods",
            "state": "refused",
            "reason": "unknown_field",
        });
        attach_unknown_field_diagnostic(&mut reply);
        assert_eq!(reply["reason"], "unknown_field");
        assert_eq!(reply["unknown_field"], "bogus");
        assert_eq!(reply["accepted_fields"], serde_json::json!(["board", "request", "submitted"]));
        assert!(reply["detail"].as_str().unwrap().contains("`bogus`"));
        assert!(reply["detail"].as_str().unwrap().contains("board, request, submitted"));
        assert!(take_last_unknown_field().is_none());
    }

    #[test]
    fn comp_plan_enforces_1mib_and_depth_64_framing() {
        let mut oversized = br#"{"board":"comp_plan","pad":""#.to_vec();
        oversized.extend(std::iter::repeat_n(b' ', 1_048_576));
        oversized.extend_from_slice(br#""}"#);
        assert_eq!(decode(&oversized), Err("frame_oversized"));

        let mut deep = br#"{"board":"comp_plan","a":"#.to_vec();
        deep.extend(std::iter::repeat_n(b'[', 66));
        deep.push(b'1');
        deep.extend(std::iter::repeat_n(b']', 66));
        deep.push(b'}');
        assert_eq!(decode(&deep), Err("depth_exceeded"));
    }

    #[test]
    fn depth_200_and_256_accepted_and_257_rejected() {
        let build_nested = |arr_levels: usize| -> Vec<u8> {
            let mut raw = br#"{"board":"qft","a":"#.to_vec();
            raw.extend(std::iter::repeat_n(b'[', arr_levels));
            raw.push(b'1');
            raw.extend(std::iter::repeat_n(b']', arr_levels));
            raw.push(b'}');
            raw
        };
        // Depth 200 (1 object + 199 arrays) and depth 256 (1 object + 255 arrays) MUST succeed!
        assert!(decode(&build_nested(199)).is_ok());
        assert!(decode(&build_nested(255)).is_ok());
        // Depth 257 (1 object + 256 arrays) MUST fail closed!
        assert_eq!(decode(&build_nested(256)), Err("invalid_or_duplicate_json"));
    }

    #[test]
    fn int_token_16384_bit_accepted_8193_digits_refused() {
        let m = (num_bigint::BigUint::from(1u32) << 16383u32) + 1u32;
        assert!(decode(format!("{{\"m\":{m}}}").as_bytes()).is_ok());
        let too_long = format!("{{\"m\":1{}}}", "0".repeat(8192));
        assert_eq!(decode(too_long.as_bytes()), Err("invalid_or_duplicate_json"));
    }
}
