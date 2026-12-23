# ForShor-Rust Multi-Language Entrant SDK & Reference Parser (`sdk/`)

Standalone user-facing entrant fixtures outside the 65-crate Cargo workspace:

- **`sdk/c/forshor_entrant.c`** (+ `Makefile`): standalone C11 fixture (`cc -std=c11 -Wall -Wextra -Werror`), zero external dependencies.
- **`sdk/rust/forshor_entrant.rs`**: standalone Rust fixture (`#![forbid(unsafe_code)]`, stdlib only).
- **`sdk/python/forshor_entrant.py`**: standalone Python 3 fixture (stdlib only).
- **`sdk/ref_parser/{json_strict.py,ref_parser.py}`**: independently authored strict RFC-8259 integer-only recursive-descent parser (zero `json.loads`, zero `forshor` imports) plus cache seal/symlink validator.
- **`sdk/compat_matrix.json`**: deterministic parity matrix proving `100%` agreement between shipped `forshor` and `ref_parser.py` across all positive fixtures and adverse ingress, schema, rotation-pricing, and cache controls.

All three entrant fixtures emit **byte-identical** canonical sorted-key RFC-8259 JSONL requests (`--dump`, `--list`, `--fixture <name>`, `--invoke <forshor_bin>`).
