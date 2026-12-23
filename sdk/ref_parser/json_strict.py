"""Independently authored strict RFC-8259 integer-only JSON parser (`sdk/ref_parser/json_strict.py`).

ZERO use of Python's `json` module (`json.loads` is never imported or called).
Implements a complete recursive-descent byte/UTF-8 scanner enforcing:
  - exact frame byte ceiling (`max_bytes`)
  - strict RFC-8259 whitespace (`0x20`, `0x09`, `0x0D`, `0x0A`)
  - exact nesting depth ceiling (`max_depth`)
  - strict string escape & UTF-16 surrogate-pair decoding
  - rejection of `$serde_json::private::*` object keys (both raw and `\\u0024` escaped)
  - rejection of duplicate object keys at every depth (after escape decoding)
  - strict integer-only numbers (rejecting floats, exponents, leading zeros, and `-0`)
  - rejection of trailing non-whitespace bytes after top-level JSON object
"""
from __future__ import annotations

from dataclasses import dataclass

RFC_WS = frozenset((0x20, 0x09, 0x0D, 0x0A))
HEX_DIGITS = frozenset(b"0123456789abcdefABCDEF")


@dataclass(frozen=True)
class ParseError(Exception):
    code: str
    reason: str

    def __str__(self) -> str:
        return f"{self.code}: {self.reason}"


class _StrictParser:
    __slots__ = ("text", "n", "pos", "depth", "max_depth")

    def __init__(self, text: str, max_depth: int) -> None:
        self.text = text
        self.n = len(text)
        self.pos = 0
        self.depth = 0
        self.max_depth = max_depth

    def _skip_ws(self) -> None:
        t, n, p = self.text, self.n, self.pos
        while p < n and ord(t[p]) in RFC_WS:
            p += 1
        self.pos = p

    def _peek(self) -> str | None:
        return self.text[self.pos] if self.pos < self.n else None

    def parse_top_object(self) -> dict:
        self._skip_ws()
        if self._peek() != "{":
            raise ParseError("E:parse-unknown-field", "top-level JSON value must be an object")
        val = self._parse_object()
        self._skip_ws()
        if self.pos != self.n:
            raise ParseError("E:parse-oversized", f"trailing bytes after JSON object at offset {self.pos}")
        return val

    def _parse_value(self):
        self._skip_ws()
        ch = self._peek()
        if ch is None:
            raise ParseError("E:parse-unknown-field", "unexpected end of JSON input")
        if ch == "{":
            return self._parse_object()
        if ch == "[":
            return self._parse_array()
        if ch == '"':
            return self._parse_string()
        if ch == "t":
            return self._expect_lit("true", True)
        if ch == "f":
            return self._expect_lit("false", False)
        if ch == "n":
            return self._expect_lit("null", None)
        if ch == "-" or ("0" <= ch <= "9"):
            return self._parse_integer_only()
        raise ParseError("E:parse-unknown-field", f"unexpected token {ch!r} at offset {self.pos}")

    def _expect_lit(self, lit: str, val):
        if self.text.startswith(lit, self.pos):
            self.pos += len(lit)
            return val
        raise ParseError("E:parse-unknown-field", f"malformed JSON literal at offset {self.pos}")

    def _parse_object(self) -> dict:
        self.depth += 1
        if self.depth > self.max_depth:
            raise ParseError("E:parse-oversized", f"JSON nesting depth exceeds {self.max_depth}")
        self.pos += 1  # '{'
        self._skip_ws()
        out: dict = {}
        if self._peek() == "}":
            self.pos += 1
            self.depth -= 1
            return out
        while True:
            self._skip_ws()
            if self._peek() != '"':
                raise ParseError("E:parse-unknown-field", f"expected string key at offset {self.pos}")
            key = self._parse_string()
            if key.startswith("$serde_json::private::"):
                raise ParseError("E:parse-private-token", f"reserved serde internal token rejected: {key}")
            if key in out:
                raise ParseError("E:parse-duplicate-key", f"duplicate JSON object key rejected: {key}")
            self._skip_ws()
            if self._peek() != ":":
                raise ParseError("E:parse-unknown-field", f"expected ':' at offset {self.pos}")
            self.pos += 1
            out[key] = self._parse_value()
            self._skip_ws()
            nxt = self._peek()
            if nxt == ",":
                self.pos += 1
                continue
            if nxt == "}":
                self.pos += 1
                self.depth -= 1
                return out
            raise ParseError("E:parse-unknown-field", f"expected ',' or '}}' at offset {self.pos}")

    def _parse_array(self) -> list:
        self.depth += 1
        if self.depth > self.max_depth:
            raise ParseError("E:parse-oversized", f"JSON nesting depth exceeds {self.max_depth}")
        self.pos += 1  # '['
        self._skip_ws()
        out: list = []
        if self._peek() == "]":
            self.pos += 1
            self.depth -= 1
            return out
        while True:
            out.append(self._parse_value())
            self._skip_ws()
            nxt = self._peek()
            if nxt == ",":
                self.pos += 1
                continue
            if nxt == "]":
                self.pos += 1
                self.depth -= 1
                return out
            raise ParseError("E:parse-unknown-field", f"expected ',' or ']' at offset {self.pos}")

    def _parse_hex4(self) -> int:
        if self.pos + 4 > self.n:
            raise ParseError("E:parse-unknown-field", "truncated \\u escape")
        seg = self.text[self.pos:self.pos + 4]
        if any(ord(c) not in HEX_DIGITS for c in seg):
            raise ParseError("E:parse-unknown-field", "invalid hex digit in \\u escape")
        self.pos += 4
        return int(seg, 16)

    def _parse_string(self) -> str:
        self.pos += 1  # opening '"'
        chars: list[str] = []
        t, n = self.text, self.n
        while self.pos < n:
            ch = t[self.pos]
            code = ord(ch)
            if ch == '"':
                self.pos += 1
                return "".join(chars)
            if ch == "\\":
                self.pos += 1
                if self.pos >= n:
                    raise ParseError("E:parse-unknown-field", "unterminated escape sequence")
                esc = t[self.pos]
                self.pos += 1
                simple = {'"': '"', "\\": "\\", "/": "/", "b": "\b", "f": "\f", "n": "\n", "r": "\r", "t": "\t"}
                if esc in simple:
                    chars.append(simple[esc])
                elif esc == "u":
                    u1 = self._parse_hex4()
                    if 0xD800 <= u1 <= 0xDBFF:
                        if self.pos + 2 > n or t[self.pos:self.pos + 2] != "\\u":
                            raise ParseError("E:parse-unknown-field", "unpaired high surrogate")
                        self.pos += 2
                        u2 = self._parse_hex4()
                        if not (0xDC00 <= u2 <= 0xDFFF):
                            raise ParseError("E:parse-unknown-field", "invalid low surrogate")
                        chars.append(chr(0x10000 + (((u1 - 0xD800) << 10) | (u2 - 0xDC00))))
                    elif 0xDC00 <= u1 <= 0xDFFF:
                        raise ParseError("E:parse-unknown-field", "unpaired low surrogate")
                    else:
                        chars.append(chr(u1))
                else:
                    raise ParseError("E:parse-unknown-field", f"invalid escape \\{esc}")
            elif code < 0x20:
                raise ParseError("E:parse-unknown-field", "unescaped control character in string")
            else:
                chars.append(ch)
                self.pos += 1
        raise ParseError("E:parse-unknown-field", "unterminated JSON string")

    def _parse_integer_only(self) -> int:
        start = self.pos
        neg = self._peek() == "-"
        if neg:
            self.pos += 1
        ch = self._peek()
        if ch == "0":
            self.pos += 1
            nxt = self._peek()
            if nxt is not None and "0" <= nxt <= "9":
                raise ParseError("E:parse-unknown-field", "leading zero in JSON integer")
            if neg and nxt not in (".", "e", "E"):
                raise ParseError("E:parse-float-forbidden", "negative zero (-0) is forbidden")
        elif ch is not None and "1" <= ch <= "9":
            self.pos += 1
            while self.pos < self.n and "0" <= self.text[self.pos] <= "9":
                self.pos += 1
        else:
            raise ParseError("E:parse-unknown-field", "malformed JSON number")
        if self._peek() in (".", "e", "E"):
            raise ParseError("E:parse-float-forbidden", "floating-point literals are forbidden")
        try:
            return int(self.text[start:self.pos], 10)
        except ValueError as exc:
            raise ParseError("E:parse-integer-too-large", f"integer_too_large: {exc}") from exc


def parse_strict_json_object(raw: bytes, *, max_bytes: int, max_depth: int) -> dict:
    if len(raw) > max_bytes:
        raise ParseError("E:parse-oversized", f"frame size {len(raw)} exceeds max_bytes {max_bytes}")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ParseError("E:parse-unknown-field", f"invalid UTF-8: {exc}") from exc
    if not text or all(ord(c) in RFC_WS for c in text):
        raise ParseError("E:parse-unknown-field", "empty JSON input")
    return _StrictParser(text, max_depth=max_depth).parse_top_object()


def encode_canonical_bytes(val) -> bytes:
    """Independent canonical sorted-key RFC-8259 serializer (zero `json` module use)."""
    if val is None:
        return b"null"
    if isinstance(val, bool):
        return b"true" if val else b"false"
    if isinstance(val, int):
        return str(val).encode("ascii")
    if isinstance(val, str):
        parts = ['"']
        for ch in val:
            o = ord(ch)
            if ch == '"':
                parts.append('\\"')
            elif ch == "\\":
                parts.append("\\\\")
            elif ch == "\b":
                parts.append("\\b")
            elif ch == "\f":
                parts.append("\\f")
            elif ch == "\n":
                parts.append("\\n")
            elif ch == "\r":
                parts.append("\\r")
            elif ch == "\t":
                parts.append("\\t")
            elif o < 0x20:
                parts.append(f"\\u{o:04x}")
            else:
                parts.append(ch)
        parts.append('"')
        return "".join(parts).encode("utf-8")
    if isinstance(val, list):
        return b"[" + b",".join(encode_canonical_bytes(x) for x in val) + b"]"
    if isinstance(val, dict):
        items = [encode_canonical_bytes(k) + b":" + encode_canonical_bytes(val[k]) for k in sorted(val.keys())]
        return b"{" + b",".join(items) + b"}"
    raise TypeError(f"unsupported JSON value type: {type(val)!r}")
