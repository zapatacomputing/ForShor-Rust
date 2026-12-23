//! Canonical Layer-0 fail-closed O(N) RFC-8259 JSON pre-scanner shared across
//! All ForShor-Rust boards, receipts, and schemas.
//!
//! Rejects oversized frames, non-UTF8 bytes, non-RFC whitespace, reserved serde
//! internal tokens (including Unicode escapes), duplicate object keys at any depth,
//! floating-point literals (including `-0`), and trailing bytes BEFORE typed
//! deserialization.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::envelope::{Refusal, RefusalClass};

pub const MAX_FRAME_BYTES: usize = 1_048_576; // 1 MiB
const MAX_NESTING_DEPTH: usize = 64;

fn is_rfc_ws(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\r' | b'\n')
}

fn trim_rfc_ws(s: &str) -> &str {
    let bytes = s.as_bytes();
    let mut start = 0;
    while start < bytes.len() && is_rfc_ws(bytes[start]) {
        start += 1;
    }
    let mut end = bytes.len();
    while end > start && is_rfc_ws(bytes[end - 1]) {
        end -= 1;
    }
    &s[start..end]
}

struct Scanner<'a> {
    text: &'a str,
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
    forbid_floats: bool,
}

impl<'a> Scanner<'a> {
    fn new(text: &'a str, forbid_floats: bool) -> Self {
        Self {
            text,
            bytes: text.as_bytes(),
            pos: 0,
            depth: 0,
            forbid_floats,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && is_rfc_ws(self.bytes[self.pos]) {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn scan_value(&mut self) -> Result<(), Refusal> {
        self.skip_ws();
        let b = self.peek().ok_or_else(|| {
            Refusal::new(
                "E:parse-unknown-field",
                RefusalClass::Rejection,
                "unexpected end of JSON input",
            )
        })?;
        match b {
            b'{' => self.scan_object(),
            b'[' => self.scan_array(),
            b'"' => {
                let _ = self.scan_string()?;
                Ok(())
            }
            b't' => self.expect_literal(b"true"),
            b'f' => self.expect_literal(b"false"),
            b'n' => self.expect_literal(b"null"),
            b'-' | b'0'..=b'9' => self.scan_number(),
            _ => Err(Refusal::new(
                "E:parse-unknown-field",
                RefusalClass::Rejection,
                format!("unexpected byte 0x{:02x} at offset {}", b, self.pos),
            )),
        }
    }

    fn expect_literal(&mut self, lit: &[u8]) -> Result<(), Refusal> {
        if self.bytes.len() >= self.pos + lit.len()
            && &self.bytes[self.pos..self.pos + lit.len()] == lit
        {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(Refusal::new(
                "E:parse-unknown-field",
                RefusalClass::Rejection,
                format!("malformed JSON literal at offset {}", self.pos),
            ))
        }
    }

    fn scan_object(&mut self) -> Result<(), Refusal> {
        self.depth += 1;
        if self.depth > MAX_NESTING_DEPTH {
            return Err(Refusal::new(
                "E:parse-oversized",
                RefusalClass::Limit,
                "JSON nesting depth exceeds 64",
            ));
        }
        self.pos += 1; // '{'
        self.skip_ws();
        let mut keys: BTreeSet<String> = BTreeSet::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(());
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(Refusal::new(
                    "E:parse-unknown-field",
                    RefusalClass::Rejection,
                    format!("expected string key at offset {}", self.pos),
                ));
            }
            let key = self.scan_string()?;
            if key == "$serde_json::private::Number" || key.starts_with("$serde_json::private::") {
                return Err(Refusal::new(
                    "E:parse-private-token",
                    RefusalClass::Rejection,
                    format!("reserved serde internal token rejected: {}", key),
                ));
            }
            if !keys.insert(key.clone()) {
                return Err(Refusal::new(
                    "E:parse-duplicate-key",
                    RefusalClass::Rejection,
                    format!("duplicate JSON object key rejected: {}", key),
                ));
            }
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(Refusal::new(
                    "E:parse-unknown-field",
                    RefusalClass::Rejection,
                    format!("expected ':' at offset {}", self.pos),
                ));
            }
            self.pos += 1;
            self.scan_value()?;
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(());
                }
                _ => {
                    return Err(Refusal::new(
                        "E:parse-unknown-field",
                        RefusalClass::Rejection,
                        format!("expected ',' or '}}' at offset {}", self.pos),
                    ));
                }
            }
        }
    }

    fn scan_array(&mut self) -> Result<(), Refusal> {
        self.depth += 1;
        if self.depth > MAX_NESTING_DEPTH {
            return Err(Refusal::new(
                "E:parse-oversized",
                RefusalClass::Limit,
                "JSON nesting depth exceeds 64",
            ));
        }
        self.pos += 1; // '['
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(());
        }
        loop {
            self.scan_value()?;
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(());
                }
                _ => {
                    return Err(Refusal::new(
                        "E:parse-unknown-field",
                        RefusalClass::Rejection,
                        format!("expected ',' or ']' at offset {}", self.pos),
                    ));
                }
            }
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, Refusal> {
        if self.pos + 4 > self.bytes.len() {
            return Err(Refusal::new(
                "E:parse-unknown-field",
                RefusalClass::Rejection,
                "truncated \\u escape",
            ));
        }
        let mut val: u16 = 0;
        for i in 0..4 {
            let d = match self.bytes[self.pos + i] {
                b'0'..=b'9' => (self.bytes[self.pos + i] - b'0') as u16,
                b'a'..=b'f' => (self.bytes[self.pos + i] - b'a' + 10) as u16,
                b'A'..=b'F' => (self.bytes[self.pos + i] - b'A' + 10) as u16,
                _ => {
                    return Err(Refusal::new(
                        "E:parse-unknown-field",
                        RefusalClass::Rejection,
                        "invalid hex digit in \\u escape",
                    ))
                }
            };
            val = (val << 4) | d;
        }
        self.pos += 4;
        Ok(val)
    }

    fn scan_string(&mut self) -> Result<String, Refusal> {
        self.pos += 1; // opening '"'
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            match b {
                b'"' => {
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    self.pos += 1;
                    let esc = self.peek().ok_or_else(|| {
                        Refusal::new(
                            "E:parse-unknown-field",
                            RefusalClass::Rejection,
                            "unterminated escape sequence",
                        )
                    })?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\x08'),
                        b'f' => out.push('\x0c'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let u1 = self.parse_hex4()?;
                            if (0xD800..=0xDBFF).contains(&u1) {
                                if self.pos + 2 > self.bytes.len()
                                    || self.bytes[self.pos] != b'\\'
                                    || self.bytes[self.pos + 1] != b'u'
                                {
                                    return Err(Refusal::new(
                                        "E:parse-unknown-field",
                                        RefusalClass::Rejection,
                                        "unpaired high surrogate in JSON string",
                                    ));
                                }
                                self.pos += 2;
                                let u2 = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&u2) {
                                    return Err(Refusal::new(
                                        "E:parse-unknown-field",
                                        RefusalClass::Rejection,
                                        "invalid low surrogate in JSON string",
                                    ));
                                }
                                let cp = 0x10000
                                    + (((u1 as u32 - 0xD800) << 10) | (u2 as u32 - 0xDC00));
                                let ch = char::from_u32(cp).ok_or_else(|| {
                                    Refusal::new(
                                        "E:parse-unknown-field",
                                        RefusalClass::Rejection,
                                        "invalid Unicode code point",
                                    )
                                })?;
                                out.push(ch);
                            } else {
                                let ch = char::from_u32(u1 as u32).ok_or_else(|| {
                                    Refusal::new(
                                        "E:parse-unknown-field",
                                        RefusalClass::Rejection,
                                        "invalid surrogate code unit in JSON string",
                                    )
                                })?;
                                out.push(ch);
                            }
                        }
                        _ => {
                            return Err(Refusal::new(
                                "E:parse-unknown-field",
                                RefusalClass::Rejection,
                                "unknown escape character in JSON string",
                            ))
                        }
                    }
                }
                0x00..=0x1F => {
                    return Err(Refusal::new(
                        "E:parse-unknown-field",
                        RefusalClass::Rejection,
                        "unescaped control character in JSON string",
                    ))
                }
                0x20..=0x7F => {
                    out.push(b as char);
                    self.pos += 1;
                }
                _ => {
                    let ch = self.text[self.pos..].chars().next().ok_or_else(|| {
                        Refusal::new(
                            "E:parse-unknown-field",
                            RefusalClass::Rejection,
                            "unterminated JSON string",
                        )
                    })?;
                    out.push(ch);
                    self.pos += ch.len_utf8();
                }
            }
        }
        Err(Refusal::new(
            "E:parse-unknown-field",
            RefusalClass::Rejection,
            "unterminated JSON string",
        ))
    }

    fn scan_number(&mut self) -> Result<(), Refusal> {
        let neg = self.peek() == Some(b'-');
        if neg {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(Refusal::new(
                        "E:parse-unknown-field",
                        RefusalClass::Rejection,
                        "leading zero in JSON integer",
                    ));
                }
                if neg && self.forbid_floats && !matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
                    return Err(Refusal::new(
                        "E:parse-float-forbidden",
                        RefusalClass::Rejection,
                        "negative zero (-0) is forbidden (coerced to IEEE float by serde_json)",
                    ));
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => {
                return Err(Refusal::new(
                    "E:parse-unknown-field",
                    RefusalClass::Rejection,
                    "malformed JSON number",
                ))
            }
        }
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            if self.forbid_floats {
                return Err(Refusal::new(
                    "E:parse-float-forbidden",
                    RefusalClass::Rejection,
                    "floating-point literals are forbidden in exact admissibility specs",
                ));
            }
            if self.peek() == Some(b'.') {
                self.pos += 1;
                if !matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(Refusal::new(
                        "E:parse-unknown-field",
                        RefusalClass::Rejection,
                        "malformed fractional JSON number",
                    ));
                }
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            if matches!(self.peek(), Some(b'e' | b'E')) {
                self.pos += 1;
                if matches!(self.peek(), Some(b'+' | b'-')) {
                    self.pos += 1;
                }
                if !matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(Refusal::new(
                        "E:parse-unknown-field",
                        RefusalClass::Rejection,
                        "malformed exponent JSON number",
                    ));
                }
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
        }
        Ok(())
    }
}

fn pre_scan_impl(raw: &[u8], max_bytes: usize, forbid_floats: bool) -> Result<&str, Refusal> {
    if raw.len() > max_bytes {
        return Err(Refusal::new(
            "E:parse-oversized",
            RefusalClass::Limit,
            format!("request size {} exceeds max frame bytes {}", raw.len(), max_bytes),
        ));
    }
    let text = std::str::from_utf8(raw).map_err(|_| {
        Refusal::new(
            "E:parse-unknown-field",
            RefusalClass::Rejection,
            "input is not valid UTF-8",
        )
    })?;
    let trimmed = trim_rfc_ws(text);
    if trimmed.is_empty() {
        return Err(Refusal::new(
            "E:parse-unknown-field",
            RefusalClass::Rejection,
            "empty JSON input",
        ));
    }
    let mut scanner = Scanner::new(trimmed, forbid_floats);
    scanner.skip_ws();
    if scanner.peek() != Some(b'{') {
        return Err(Refusal::new(
            "E:parse-unknown-field",
            RefusalClass::Rejection,
            "top-level JSON value must be an object (only RFC-8259 ASCII whitespace allowed)",
        ));
    }
    scanner.scan_object()?;
    scanner.skip_ws();
    if scanner.pos != trimmed.len() {
        return Err(Refusal::new(
            "E:parse-oversized",
            RefusalClass::Rejection,
            format!("trailing bytes after JSON object starting at offset {}", scanner.pos),
        ));
    }
    Ok(trimmed)
}

/// Fail-closed pre-scan of any exact integer-only JSON object frame (requests and receipts).
pub fn pre_scan_json_object(raw: &[u8]) -> Result<&str, Refusal> {
    pre_scan_impl(raw, MAX_FRAME_BYTES, true)
}

/// Fail-closed pre-scan permitting cached JSON receipt replies that may include display-only floats
/// (still strictly forbidding duplicate keys, `$serde_json::private::*`, depth > 64, trailing bytes).
pub fn pre_scan_json_object_allow_display_floats(raw: &[u8], max_bytes: usize) -> Result<&str, Refusal> {
    pre_scan_impl(raw, max_bytes, false)
}

pub const SUPPORTED_SCHEMA_VERSION: &str = "forshor/v1";

/// Validate optional top-level `schema_version` (`"forshor/v1"`, integer `1`, or omitted).
/// Any unsupported or future schema version fails closed with `E:unsupported-schema-version`.
pub fn check_schema_version_value(sv: &serde_json::Value) -> Result<(), Refusal> {
    let ok = match sv {
        serde_json::Value::String(s) => s == SUPPORTED_SCHEMA_VERSION,
        serde_json::Value::Number(n) => n.as_u64() == Some(1),
        _ => false,
    };
    if ok {
        Ok(())
    } else {
        Err(Refusal::new(
            "E:unsupported-schema-version",
            RefusalClass::Rejection,
            format!(
                "unsupported_schema_version: unsupported schema_version {} (supported: {})",
                sv, SUPPORTED_SCHEMA_VERSION
            ),
        ))
    }
}
