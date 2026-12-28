"""Guards for byte-pinned kernel functions whose proved formula is not a priced cost.

`rns_arith_s5_core::unary_shared_lookup_ands` is extracted to Lean and proved exactly as
written (2^a - a - 1), so its bytes stay pinned. That formula is NOT what the unary-shared
circuit costs: the circuit is priced by `forshor-kernel-merged-window::unary_iteration_ands`
(2^a - 2 AND pairs per load). Until the crate is re-extracted, nothing may call the old
function, or a proved-but-wrong count could reach a price again.
"""

from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
NAME = "unary_shared_lookup_ands"

# where the function may legitimately appear: its own crate and its provenance records
ALLOWED = (
    REPO / "crates/kernel/rns_arith_s5_core",
    REPO / "provenance",
)
SKIP_DIRS = {"target", ".git", "__pycache__", "node_modules"}
SUFFIXES = {".rs", ".py", ".toml", ".json", ".lean", ".md", ".mts", ".ts", ".yml", ".yaml"}


def _inside(path, roots):
    return any(root == path or root in path.parents for root in roots)


def test_the_orphaned_unary_shared_row_has_no_reference_outside_its_crate():
    hits = []
    for path in REPO.rglob("*"):
        if not path.is_file() or path.suffix not in SUFFIXES:
            continue
        rel_parts = set(path.relative_to(REPO).parts)
        if rel_parts & SKIP_DIRS:
            continue
        if _inside(path, ALLOWED) or path == Path(__file__).resolve():
            continue
        text = path.read_text(errors="ignore")
        if NAME in text:
            line = next(i for i, l in enumerate(text.splitlines(), 1) if NAME in l)
            hits.append(f"{path.relative_to(REPO)}:{line}")
    assert not hits, (
        f"{NAME} (2^a - a - 1) is proved but is not the priced unary-shared cost; "
        f"price unary iteration with forshor-kernel-merged-window::unary_iteration_ands. "
        f"Found: {hits}"
    )


def test_the_provenance_row_says_so():
    import json

    prov = json.loads((REPO / "provenance/PROVENANCE.json").read_text())
    row = prov["s5_aeneas_lean_kernels"]["kernels"]["rns_arith_s5_core"]
    note = row.get("priced_cost_note", "")
    assert NAME in note and "NOT the priced" in note and "unary_iteration_ands" in note
