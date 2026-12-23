//! Zero-dep strict O(N) RFC-8259 JSON object pre-scanner (V-03).
//! Rejects duplicate keys at any depth, `$serde_json::private::*` keys (incl. `\uXXXX`),
//! floating-point literals, non-UTF8, non-object roots, excessive depth, and trailing bytes.

use std::collections::BTreeSet;

const MAX_NESTING_DEPTH: usize = 64;

fn is_rfc_ws(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\r' | b'\n')
}

struct Scanner<'a> {
    text: &'a str,
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
}

impl<'a> Scanner<'a> {
    fn new(text: &'a str) -> Self {
        Self { text, bytes: text.as_bytes(), pos: 0, depth: 0 }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && is_rfc_ws(self.bytes[self.pos]) {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn expect_lit(&mut self, lit: &[u8]) -> Result<(), &'static str> {
        if self.bytes.len() >= self.pos + lit.len()
            && &self.bytes[self.pos..self.pos + lit.len()] == lit
        {
            self.pos += lit.len();
            Ok(())
        } else {
            Err("malformed JSON literal")
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, &'static str> {
        if self.pos + 4 > self.bytes.len() {
            return Err("truncated unicode escape");
        }
        let mut val: u16 = 0;
        for i in 0..4 {
            let d = match self.bytes[self.pos + i] {
                b'0'..=b'9' => (self.bytes[self.pos + i] - b'0') as u16,
                b'a'..=b'f' => (self.bytes[self.pos + i] - b'a' + 10) as u16,
                b'A'..=b'F' => (self.bytes[self.pos + i] - b'A' + 10) as u16,
                _ => return Err("invalid hex digit in unicode escape"),
            };
            val = (val << 4) | d;
        }
        self.pos += 4;
        Ok(val)
    }

    fn scan_string(&mut self) -> Result<String, &'static str> {
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b'"' => {
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    self.pos += 1;
                    let esc = self.peek().ok_or("unterminated escape")?;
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
                                    return Err("unpaired high surrogate");
                                }
                                self.pos += 2;
                                let u2 = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&u2) {
                                    return Err("invalid low surrogate");
                                }
                                let cp = 0x10000
                                    + (((u1 as u32 - 0xD800) << 10) | (u2 as u32 - 0xDC00));
                                out.push(char::from_u32(cp).ok_or("invalid unicode code point")?);
                            } else {
                                out.push(char::from_u32(u1 as u32).ok_or("invalid surrogate")?);
                            }
                        }
                        _ => return Err("unknown JSON escape"),
                    }
                }
                0x00..=0x1F => return Err("unescaped control character"),
                b @ 0x20..=0x7F => {
                    out.push(b as char);
                    self.pos += 1;
                }
                _ => {
                    let ch = self.text[self.pos..].chars().next().ok_or("unterminated string")?;
                    out.push(ch);
                    self.pos += ch.len_utf8();
                }
            }
        }
        Err("unterminated JSON string")
    }

    fn scan_integer(&mut self) -> Result<(), &'static str> {
        let neg = self.peek() == Some(b'-');
        if neg {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err("leading zero in JSON integer");
                }
                if neg && !matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
                    return Err("negative zero forbidden");
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err("malformed JSON number"),
        }
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            return Err("floating-point literals forbidden");
        }
        Ok(())
    }

    fn scan_value(&mut self) -> Result<(), &'static str> {
        self.skip_ws();
        match self.peek().ok_or("unexpected end of JSON")? {
            b'{' => self.scan_object(),
            b'[' => self.scan_array(),
            b'"' => self.scan_string().map(|_| ()),
            b't' => self.expect_lit(b"true"),
            b'f' => self.expect_lit(b"false"),
            b'n' => self.expect_lit(b"null"),
            b'-' | b'0'..=b'9' => self.scan_integer(),
            _ => Err("unexpected byte in JSON"),
        }
    }

    fn scan_array(&mut self) -> Result<(), &'static str> {
        self.depth += 1;
        if self.depth > MAX_NESTING_DEPTH {
            return Err("JSON nesting depth exceeded");
        }
        self.pos += 1;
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
                _ => return Err("expected ',' or ']'"),
            }
        }
    }

    fn scan_object(&mut self) -> Result<(), &'static str> {
        self.depth += 1;
        if self.depth > MAX_NESTING_DEPTH {
            return Err("JSON nesting depth exceeded");
        }
        self.pos += 1;
        self.skip_ws();
        let mut keys = BTreeSet::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(());
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err("expected string key");
            }
            let key = self.scan_string()?;
            if key.starts_with("$serde_json::private::") {
                return Err("reserved serde internal token rejected");
            }
            if !keys.insert(key) {
                return Err("duplicate JSON object key rejected");
            }
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err("expected ':'");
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
                _ => return Err("expected ',' or '}'"),
            }
        }
    }
}

pub fn pre_scan_json_object(raw: &[u8]) -> Result<&str, &'static str> {
    let text = std::str::from_utf8(raw).map_err(|_| "input is not valid UTF-8")?;
    let bytes = text.as_bytes();
    let mut start = 0;
    while start < bytes.len() && is_rfc_ws(bytes[start]) {
        start += 1;
    }
    let mut end = bytes.len();
    while end > start && is_rfc_ws(bytes[end - 1]) {
        end -= 1;
    }
    let trimmed = &text[start..end];
    if trimmed.is_empty() {
        return Err("empty JSON input");
    }
    let mut sc = Scanner::new(trimmed);
    if sc.peek() != Some(b'{') {
        return Err("top-level JSON value must be an object");
    }
    sc.scan_object()?;
    sc.skip_ws();
    if sc.pos != trimmed.len() {
        return Err("trailing bytes after JSON object");
    }
    Ok(trimmed)
}
