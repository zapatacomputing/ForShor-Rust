"""Read a design tree and re-derive what it costs, independently of the Rust pricer.

`forshor design-tree --json` prints the one plan the platform prices. This module reads
that document, builds a Qualtran bloq for every node and every connector, and folds the
widths with the same three laws the verified kernel uses:

  * a sequence holds the maximum of its children, never their sum;
  * a parallel block peaks at `max(peak_a + live_b, peak_b + live_a)`, which is not a
    sum either, because what one side holds resident is all the other side must clear;
  * a tree node takes the maximum over its children and its own part -- in ledger order,
    children first -- and then adds the frame it reserves for the whole node.

A controlled node is priced by asking its provider for the controlled construction. The
fold never derives a controlled cost from the body, because a provider that knows a
cheaper controlled circuit is entitled to charge for that one.

Rotations are priced per epsilon with the Clifford+T model: the error pool is divided
among the rotations the design actually turns, and the T per rotation follows from that
epsilon. There is no flat rate anywhere in this file.

Everything else costs what Qualtran says it costs. There is no dial for what a Toffoli is
worth: each provider wires its own uncompute, so a conjunction undone by measurement is
free where a coherently undone one is a second Toffoli, and the T follows from the gates
that are actually there.

The vocabularies -- connectors, overlay forms and scopes, module slots, leaf forms -- are
read out of the schema sources at load time rather than retyped here, so a word added on
the Rust side cannot quietly go missing on this one.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import cached_property, lru_cache
from pathlib import Path
import re
from typing import Any, Callable, Dict, Mapping, Optional, Sequence, Tuple

import attrs

from qualtran import Bloq, QBit, Register, Signature
from qualtran.resource_counting import (
    BloqCountDictT,
    GateCounts,
    QECGatesCost,
    SympySymbolAllocator,
    get_cost_value,
)

from .bloqs import leaf_forms, overlays
from .bloqs.leaf_forms import LeafFormError, NodeBuild
from .bloqs.overlays import OverlayError

DESIGN_TREE_SCHEMA = "forshor.design_tree/v1"

#: The share of the global budget (delta = 1/100) that rotation synthesis may spend.
ROTATION_POOL = Fraction(1, 200)

#: Where each family's coefficients are declared, as `(file, line, name)` under the
#: Clifford+T scaling model's own tree. `test_rotation_coefficients_cite_their_source`
#: reads these lines and refuses any pair that has drifted from its source.
ROTATION_MODEL_SOURCES: Dict[str, Tuple[str, int, str]] = {
    overlays.FAMILY_ROSS_SELINGER: ("tcount/budget.py", 70, "C_SYN_MEASURED"),
    overlays.FAMILY_FALLBACK: ("tcount/fair.py", 89, "FALLBACK"),
    overlays.FAMILY_MIXED_FALLBACK: ("tcount/catalysis.py", 53, "MIXED_FALLBACK"),
}

#: Clifford+T cost per rotation: `a * log2(1 / eps) + b`, by synthesis family. Every pair
#: is the one declared at `ROTATION_MODEL_SOURCES`, written as exact rationals:
#: `C_SYN_MEASURED = (3.075, 0.86)`, `FALLBACK = (1.03, 5.75)`, `MIXED_FALLBACK = (0.53, 4.86)`.
#: Ross-Selinger takes the operator-norm epsilon; the measured families take the
#: diamond-norm epsilon, which is twice the operator-norm share.
ROTATION_MODELS: Dict[str, Tuple[Fraction, Fraction, int]] = {
    overlays.FAMILY_ROSS_SELINGER: (Fraction(3075, 1000), Fraction(86, 100), 1),
    overlays.FAMILY_FALLBACK: (Fraction(103, 100), Fraction(575, 100), 2),
    overlays.FAMILY_MIXED_FALLBACK: (Fraction(53, 100), Fraction(486, 100), 2),
}

#: Fractional bits kept in the rational logarithm, matching the platform's convention.
LOG2_FRACTION_BITS = 48

#: The connectors this reader knows how to fold, in the schema's declaration order. The
#: tags themselves come from the schema; a connector added there and not here is refused
#: rather than quietly dropped.
HANDLED_CONNECTORS = (
    "Seq", "Ctrl", "Adj", "Repeat", "Par", "TreeNode", "WindowStep", "Module", "Overlay",
)


class DesignTreeError(ValueError):
    """The design tree cannot be read, or cannot be priced."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code


def _refuse(code: str, message: str) -> DesignTreeError:
    return DesignTreeError(code, message)


# =============================================================================
# The schema, read from its source rather than retyped
# =============================================================================


def repo_root() -> Path:
    return Path(__file__).resolve().parent.parent.parent


@dataclass(frozen=True)
class DesignSchema:
    """The design-tree vocabulary, as the Rust schema declares it."""

    overlay_forms: Tuple[str, ...]
    overlay_scopes: Tuple[str, ...]
    module_slots: Tuple[str, ...]
    measured_forms: Tuple[str, ...]
    connector_tags: Dict[str, int]
    #: The `TreeNode` connector's own fields, in declaration order: how many children it
    #: branches into, then the workspace it frames. The names are the schema's, so a
    #: rename upstream travels here without a change to this reader.
    tree_node_fields: Tuple[str, str]
    node_tag: int
    max_fold_depth: int
    max_tree_nodes: int
    leaf_forms: Tuple[str, ...]

    @cached_property
    def tag_names(self) -> Dict[int, str]:
        return {tag: name for name, tag in self.connector_tags.items()}


def _const_str_list(text: str, name: str) -> Tuple[str, ...]:
    match = re.search(rf"const\s+{name}\s*:\s*&\[&str\]\s*=\s*&\[(.*?)\];", text, re.S)
    if match is None:
        raise _refuse("schema_unreadable", f"{name} is not declared in the design-tree schema")
    return tuple(re.findall(r'"([^"]+)"', match.group(1)))


def _const_usize(text: str, name: str) -> int:
    match = re.search(rf"const\s+{name}\s*:\s*usize\s*=\s*([^;]+);", text)
    if match is None:
        raise _refuse("schema_unreadable", f"{name} is not declared in the design-tree schema")
    return int(eval(match.group(1).strip(), {"__builtins__": {}}))  # noqa: S307 - integers only


def _connector_tags(text: str) -> Tuple[Dict[str, int], int]:
    """Read the preorder token of every connector straight out of the encoder."""
    start = text.index("fn to_tokens")
    body = text[start:]
    tags: Dict[str, int] = {}
    for match in re.finditer(r"Connector::(\w+)", body):
        rest = body[match.end():]
        token = re.search(r"tokens\.(?:extend\(\[|push\()\s*(\d+)", rest)
        if token is None:
            raise _refuse("schema_unreadable", f"no token for connector {match.group(1)}")
        tags.setdefault(match.group(1), int(token.group(1)))
    node = re.search(r"tokens\.extend\(\[(\d+),\s*idx\]\)", body)
    if node is None:
        raise _refuse("schema_unreadable", "no token for a node")
    order = re.search(r"pub enum Connector \{(.*?)\n\}", text, re.S)
    if order is None:
        raise _refuse("schema_unreadable", "the connector enum is not declared")
    declared = [m for m in re.findall(r"^    (\w+)", order.group(1), re.M)]
    if sorted(declared) != sorted(tags):
        raise _refuse("schema_unreadable", "the connector enum and its encoder disagree")
    return {name: tags[name] for name in declared}, int(node.group(1))


def _tree_node_fields(text: str) -> Tuple[str, str]:
    """The `TreeNode` variant's two fields, in the order the schema declares them."""
    match = re.search(r"TreeNode\s*\{([^}]*)\}", text)
    if match is None:
        raise _refuse("schema_unreadable", "the TreeNode connector is not declared")
    fields = re.findall(r"(\w+)\s*:", match.group(1))
    if len(fields) != 2:
        raise _refuse("schema_unreadable",
                      f"TreeNode declares {len(fields)} fields, this reader folds two")
    return fields[0], fields[1]


def _leaf_forms(text: str) -> Tuple[str, ...]:
    match = re.search(r'"leaf"\s*:\s*\{\s*"forms"\s*:\s*\[(.*?)\]', text, re.S)
    if match is None:
        raise _refuse("schema_unreadable", "the board contract declares no leaf forms")
    return tuple(re.findall(r'"([^"]+)"', match.group(1)))


@lru_cache(maxsize=4)
def load_schema(root: Optional[str] = None) -> DesignSchema:
    """Load the vocabulary from the schema sources under `root` (the repository by default)."""
    base = Path(root) if root else repo_root()
    tree_src = base / "crates" / "forshor-schema" / "src" / "design_tree.rs"
    contract_src = base / "crates" / "forshor-cli" / "src" / "compose" / "contract.rs"
    try:
        tree_text = tree_src.read_text()
        contract_text = contract_src.read_text()
    except OSError as err:
        raise _refuse("schema_unreadable", f"cannot read the schema sources: {err}") from err
    tags, node_tag = _connector_tags(tree_text)
    return DesignSchema(
        overlay_forms=_const_str_list(tree_text, "OVERLAY_FORMS"),
        overlay_scopes=_const_str_list(tree_text, "OVERLAY_SCOPES"),
        module_slots=_const_str_list(tree_text, "MODULE_SLOTS"),
        measured_forms=_const_str_list(tree_text, "MEASURED_FORMS"),
        connector_tags=tags,
        tree_node_fields=_tree_node_fields(tree_text),
        node_tag=node_tag,
        max_fold_depth=_const_usize(tree_text, "MAX_FOLD_DEPTH"),
        max_tree_nodes=_const_usize(tree_text, "MAX_TREE_NODES"),
        leaf_forms=_leaf_forms(contract_text),
    )


# =============================================================================
# Node providers
# =============================================================================


@attrs.frozen
class NodeCtx:
    """What a node is priced under: control, adjointness, its module, its overlay."""

    controlled: bool = False
    adjoint: bool = False
    #: The slot of the nearest enclosing module, which is what an overlay scope names.
    module_slot: Optional[str] = None
    #: The nearest enclosing overlay, as `(scope, form)`.
    overlay: Optional[Tuple[str, str]] = None


def _width(params: Mapping[str, Any], name: str, default: Optional[int] = None) -> int:
    value = params.get(name, default)
    if type(value) is bool or type(value) is not int or value < 1:
        raise _refuse("provider_params", f"{name}={value!r} is not a width")
    return value


def _leaf_shape(params: Mapping[str, Any], names: Sequence[str]) -> Tuple[int, ...]:
    return tuple(_width(params, n) for n in names)


def _leaf_form_name(params: Mapping[str, Any], schema: DesignSchema) -> str:
    form = params.get("form", leaf_forms.DEFAULT_LEAF_FORM)
    if form not in schema.leaf_forms:
        raise _refuse("provider_params", f"unknown leaf form {form!r}")
    return form


def _pp_leaf(params: Mapping[str, Any], ctx: NodeCtx, schema: DesignSchema) -> NodeBuild:
    controlled = ctx.controlled or bool(params.get("controlled", False))
    return leaf_forms.leaf_form_bloq(
        _leaf_form_name(params, schema), _leaf_shape(params, ("wx", "wz")),
        controlled=controlled,
        **({"catalyst_bits": params["catalyst_bits"]} if "catalyst_bits" in params else {}),
    )


def _pp_signed_leaf(params: Mapping[str, Any], ctx: NodeCtx, schema: DesignSchema) -> NodeBuild:
    wx, wz = _leaf_shape(params, ("wx", "wz"))
    bloq = leaf_forms.ProductAccumulatorLeafBloq(wx, wz, signed=True, controlled=ctx.controlled)
    peak, live = bloq.widths
    return NodeBuild(bloq, peak, live)


def _ptp_leaf(params: Mapping[str, Any], ctx: NodeCtx, schema: DesignSchema) -> NodeBuild:
    return leaf_forms.leaf_form_bloq(
        _leaf_form_name(params, schema), _leaf_shape(params, ("wx", "wy", "wz")),
        controlled=ctx.controlled,
    )


def _ptp_signed_triple(params: Mapping[str, Any], ctx: NodeCtx, schema: DesignSchema) -> NodeBuild:
    shape = _leaf_shape(params, ("wx", "wy", "wz"))
    return leaf_forms.leaf_form_bloq(leaf_forms.SIGNED_PRODUCT_FORM, shape,
                                     controlled=ctx.controlled)


def _band_own(params: Mapping[str, Any], ctx: NodeCtx, schema: DesignSchema) -> NodeBuild:
    return leaf_forms.band_own(_width(params, "n"), _width(params, "scratch", 1),
                               controlled=ctx.controlled)


def _adder_template(params: Mapping[str, Any], ctx: NodeCtx, schema: DesignSchema) -> NodeBuild:
    return leaf_forms.template_adder(_width(params, "width"), controlled=ctx.controlled)


def _negate_template(params: Mapping[str, Any], ctx: NodeCtx, schema: DesignSchema) -> NodeBuild:
    return leaf_forms.template_negation(_width(params, "width"), controlled=ctx.controlled)


def _hrs_signed_leaf(params: Mapping[str, Any], ctx: NodeCtx, schema: DesignSchema) -> NodeBuild:
    return leaf_forms.hrs_signed_leaf(_width(params, "width"), controlled=ctx.controlled)


def _sliced_adder(params: Mapping[str, Any], ctx: NodeCtx, schema: DesignSchema) -> NodeBuild:
    shifts = params.get("shifts")
    if not isinstance(shifts, (list, tuple)) or not shifts:
        raise _refuse("provider_params", f"shifts={shifts!r} is not a list of shifts")
    return leaf_forms.sliced_adder_split(_width(params, "width"), shifts,
                                         controlled=ctx.controlled)


def _unary_lookup(params: Mapping[str, Any], ctx: NodeCtx, schema: DesignSchema) -> NodeBuild:
    measured = params.get("measured", True)
    if type(measured) is not bool:
        raise _refuse("provider_params", f"measured={measured!r} is not a boolean")
    if measured and ctx.adjoint:
        raise _refuse("design_tree_adj_not_adjointable",
                      "a lookup undone by measurement cannot sit under Adj")
    return leaf_forms.unary_lookup_leaf(_width(params, "address_bits"),
                                        data_bits=_width(params, "data_bits", 1),
                                        measured=measured, controlled=ctx.controlled)


def _qft(params: Mapping[str, Any], ctx: NodeCtx, schema: DesignSchema) -> NodeBuild:
    width = _width(params, "width")
    inverse = bool(params.get("inverse", False))
    bloq = leaf_forms.ExactQftLeafBloq(width, inverse, controlled=ctx.controlled)
    peak, live = bloq.widths
    return NodeBuild(bloq, peak, live)


#: Provider id -> how that node is built. A node naming anything else is refused.
PROVIDERS: Dict[str, Callable[[Mapping[str, Any], NodeCtx, DesignSchema], NodeBuild]] = {
    "pp.leaf": _pp_leaf,
    "pp.signed_leaf": _pp_signed_leaf,
    "pp.band_own": _band_own,
    "ptp.leaf": _ptp_leaf,
    "ptp.signed_triple": _ptp_signed_triple,
    "adder.template": _adder_template,
    "adder.sliced": _sliced_adder,
    "negate.template": _negate_template,
    "hrs.signed_leaf": _hrs_signed_leaf,
    "lookup.unary": _unary_lookup,
    "qft.exact": _qft,
}


# =============================================================================
# Connector bloqs
# =============================================================================


def _connector_signature() -> Signature:
    return Signature([Register("design", QBit())])


@attrs.frozen
class SeqBloq(Bloq):
    """Children, one after another."""

    children: Tuple[Bloq, ...]

    @cached_property
    def signature(self) -> Signature:
        return _connector_signature()

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        for child in self.children:
            counts[child] += 1
        return counts

    def __str__(self) -> str:
        return f"Seq({len(self.children)})"


@attrs.frozen
class ParBloq(SeqBloq):
    """Children side by side. Same gates as a sequence; the width law is what differs."""

    def __str__(self) -> str:
        return f"Par({len(self.children)})"


@attrs.frozen
class TreeNodeBloq(Bloq):
    """A tree node: its children in ledger order, then its own part, inside one frame."""

    children: Tuple[Bloq, ...]
    arity: int
    frame: int

    @cached_property
    def signature(self) -> Signature:
        return _connector_signature()

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        counts: Counter = Counter()
        for child in self.children:
            counts[child] += 1
        return counts

    def __str__(self) -> str:
        return f"TreeNode(k={self.arity},frame={self.frame})"


@attrs.frozen
class RepeatBloq(Bloq):
    """One child, run `count` times."""

    child: Bloq
    count: int
    windowed: bool = False

    @cached_property
    def signature(self) -> Signature:
        return _connector_signature()

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        return {self.child: self.count}

    def __str__(self) -> str:
        return f"{'WindowStep' if self.windowed else 'Repeat'}(x{self.count})"


@attrs.frozen
class PassThroughBloq(Bloq):
    """A connector that labels its child without changing what it costs."""

    child: Bloq
    label: str

    @cached_property
    def signature(self) -> Signature:
        return _connector_signature()

    def build_call_graph(self, ssa: SympySymbolAllocator) -> BloqCountDictT:
        return {self.child: 1}

    def __str__(self) -> str:
        return f"{self.label}({self.child})"


# =============================================================================
# Reading the document
# =============================================================================


@attrs.frozen
class Widths:
    """What a subtree holds: `peak` at its widest, `live` on entry and on exit."""

    peak: int
    live: int


@attrs.frozen
class Built:
    bloq: Bloq
    widths: Widths
    rotations: Dict[str, int]
    elements: int


def _tree_of(document: Mapping[str, Any]) -> Mapping[str, Any]:
    """Accept the `design-tree --json` reply, the tree inside it, or a bare root."""
    if not isinstance(document, Mapping):
        raise _refuse("design_tree_arity", "a design tree is a JSON object")
    if "tree" in document:
        document = document["tree"]
    if "root" in document:
        return document
    if "Node" in document or "Conn" in document:
        return {"root": document, "geometry": None}
    if document.get("ok") is False:
        raise _refuse(str(document.get("reason", "design_tree_arity")),
                      "the design-tree reply is a refusal, not a tree")
    raise _refuse("design_tree_arity", "the document carries no design tree")


def _conn_name(conn: Any, schema: DesignSchema) -> Tuple[str, Mapping[str, Any]]:
    if isinstance(conn, str):
        return conn, {}
    if isinstance(conn, Mapping) and len(conn) == 1:
        name, payload = next(iter(conn.items()))
        if not isinstance(payload, Mapping):
            raise _refuse("design_tree_arity", f"connector {name} carries no fields")
        return name, payload
    raise _refuse("design_tree_arity", f"{conn!r} is not a connector")


def _count_field(payload: Mapping[str, Any], name: str) -> int:
    value = payload.get(name)
    if type(value) is bool or type(value) is not int or value < 0:
        raise _refuse("design_tree_arity", f"{name}={value!r} is not a count")
    if value == 0:
        raise _refuse("design_tree_repeat_zero", f"{name} must be at least one")
    return value


def _combine(a: Widths, b: Widths, parallel: bool) -> Widths:
    if parallel:
        return Widths(max(a.peak + b.live, b.peak + a.live), a.live + b.live)
    return Widths(max(a.peak, b.peak), max(a.live, b.live))


def _merge_rotations(into: Dict[str, int], more: Mapping[str, int], times: int = 1) -> None:
    for family, count in more.items():
        into[family] = into.get(family, 0) + count * times


def _build_node(node: Mapping[str, Any], ctx: NodeCtx, schema: DesignSchema) -> Built:
    provider = node.get("provider")
    if not isinstance(provider, str) or provider not in PROVIDERS:
        raise _refuse("provider_unknown", f"no provider is registered as {provider!r}")
    params = node.get("params") or {}
    if not isinstance(params, Mapping):
        raise _refuse("provider_params", "node params must be an object")
    coherent = bool(node.get("coherent", True))
    adjointable = bool(node.get("adjointable", True))
    if ctx.adjoint and not (coherent and adjointable):
        raise _refuse("design_tree_adj_not_adjointable",
                      f"node {provider!r} under Adj is not coherent and adjointable")
    if ctx.controlled and not coherent:
        raise _refuse("design_tree_ctrl_incoherent", f"node {provider!r} under Ctrl is not coherent")
    try:
        build = PROVIDERS[provider](params, ctx, schema)
        if ctx.overlay is not None:
            scope, form = ctx.overlay
            build = overlays.apply_overlay(
                form, build, scope=scope, module_slot=ctx.module_slot,
                controlled=ctx.controlled, adjoint=ctx.adjoint,
                measured_forms=schema.measured_forms,
            )
    except (LeafFormError, OverlayError) as err:
        raise _refuse(err.code, str(err)) from err
    rotations = {build.family: overlays.rotation_sites(build.bloq)}
    return Built(build.bloq, Widths(build.peak, build.live), rotations, 1)


def _build(tree: Any, ctx: NodeCtx, schema: DesignSchema, depth: int) -> Built:
    if not isinstance(tree, Mapping) or len(tree) != 1:
        raise _refuse("design_tree_arity", f"{tree!r} is neither a node nor a connector")
    kind, body = next(iter(tree.items()))
    if kind == "Node":
        return _build_node(body, ctx, schema)
    if kind != "Conn":
        raise _refuse("design_tree_arity", f"unknown tree element {kind!r}")
    depth += 1
    if depth > schema.max_fold_depth:
        raise _refuse("design_tree_too_deep", "connector nesting exceeds the depth limit")
    name, payload = _conn_name(body.get("conn"), schema)
    if name not in schema.connector_tags:
        raise _refuse("design_tree_arity", f"unknown connector {name!r}")
    if set(schema.connector_tags) != set(HANDLED_CONNECTORS):
        raise _refuse("design_tree_arity",
                      "the schema declares connectors this reader does not handle: "
                      f"{sorted(set(schema.connector_tags) ^ set(HANDLED_CONNECTORS))}")
    tag = schema.connector_tags[name]
    children = body.get("children")
    if not isinstance(children, list):
        raise _refuse("design_tree_arity", "a connector carries a list of children")
    seq_tag, ctrl_tag, adj_tag = (schema.connector_tags[c] for c in HANDLED_CONNECTORS[:3])
    repeat_tag, par_tag, tree_tag = (schema.connector_tags[c] for c in HANDLED_CONNECTORS[3:6])
    window_tag, module_tag, overlay_tag = (schema.connector_tags[c] for c in HANDLED_CONNECTORS[6:])

    if tag in (seq_tag, par_tag):
        if not children:
            raise _refuse("design_tree_empty", "a sequence or parallel block needs a child")
    elif tag == tree_tag:
        arity_field, _frame_field = schema.tree_node_fields
        arity = _count_field(payload, arity_field)
        if arity < 2:
            raise _refuse("design_tree_arity", "a tree node branches into at least two")
        if len(children) not in (arity, 2 * arity):
            raise _refuse("design_tree_arity",
                          f"{arity_field} {arity} needs {2 * arity} children, got {len(children)}")
    elif len(children) != 1:
        raise _refuse("design_tree_arity",
                      f"connector {name} needs exactly one child, got {len(children)}")

    child_ctx = ctx
    if tag == ctrl_tag:
        _count_field(payload, "controls")
        child_ctx = attrs.evolve(ctx, controlled=True)
    elif tag == adj_tag:
        child_ctx = attrs.evolve(ctx, adjoint=True)
    elif tag == overlay_tag:
        scope, form = payload.get("scope"), payload.get("form")
        if scope not in schema.overlay_scopes or form not in schema.overlay_forms:
            raise _refuse("design_tree_overlay_unknown",
                          f"unknown overlay scope {scope!r} or form {form!r}")
        if form in schema.measured_forms and (ctx.controlled or ctx.adjoint):
            raise _refuse(overlays.OVERLAY_MEASURED_CTRL,
                          f"measured overlay form {form!r} under Ctrl or Adj")
        if ctx.overlay is not None:
            try:
                overlays.refuse_nested(ctx.overlay[1], form)
            except OverlayError as err:
                raise _refuse(err.code, str(err)) from err
        child_ctx = attrs.evolve(ctx, overlay=(scope, form))
    elif tag == module_tag:
        slot = payload.get("slot")
        if slot not in schema.module_slots:
            raise _refuse("design_tree_module_unknown", f"unknown module slot {slot!r}")
        child_ctx = attrs.evolve(ctx, module_slot=slot)

    order = list(range(len(children)))
    if tag == tree_tag:  # ledger order: the children, then the node's own part
        order = order[1:] + order[:1]
    parts = [_build(children[i], child_ctx, schema, depth) for i in order]
    elements = 1 + sum(p.elements for p in parts)
    if elements > schema.max_tree_nodes:
        raise _refuse("design_tree_too_large", "design tree exceeds the element limit")

    widths = parts[0].widths
    for part in parts[1:]:
        widths = _combine(widths, part.widths, parallel=(tag == par_tag))
    rotations: Dict[str, int] = {}
    for part in parts:
        _merge_rotations(rotations, part.rotations)
    kids = tuple(p.bloq for p in parts)

    if tag == par_tag:
        bloq: Bloq = ParBloq(kids)
    elif tag == seq_tag:
        bloq = SeqBloq(kids)
    elif tag == tree_tag:
        arity_field, frame_field = schema.tree_node_fields
        frame = payload.get(frame_field, 0)
        if type(frame) is bool or type(frame) is not int or frame < 0:
            raise _refuse("design_tree_arity", f"{frame_field}={frame!r} is not a width")
        bloq = TreeNodeBloq(kids, payload[arity_field], frame)
        widths = Widths(widths.peak + frame, widths.live + frame)
    elif tag in (repeat_tag, window_tag):
        count = _count_field(payload, "count" if tag == repeat_tag else "windows")
        bloq = RepeatBloq(kids[0], count, windowed=(tag == window_tag))
        rotations = {f: c * count for f, c in rotations.items()}
    else:
        bloq = PassThroughBloq(kids[0], name)
    return Built(bloq, widths, rotations, elements)


def build_design(document: Mapping[str, Any]) -> Built:
    """Read the document and build the whole design: its bloq, widths and rotations."""
    schema = load_schema()
    tree = _tree_of(document)
    if tree.get("schema") not in (None, DESIGN_TREE_SCHEMA):
        raise _refuse("design_tree_arity", f"unexpected schema {tree.get('schema')!r}")
    return _build(tree["root"], NodeCtx(), schema, 0)


def bloq_for(document: Mapping[str, Any]) -> Bloq:
    """One Qualtran bloq for the whole design, built per node and per connector."""
    return build_design(document).bloq


def widths_for(document: Mapping[str, Any]) -> Widths:
    """The folded peak and resident widths of the design."""
    return build_design(document).widths


# =============================================================================
# Rotation pricing
# =============================================================================


#: Working precision of the rational logarithm's mantissa, in bits.
_LOG2_MANTISSA_BITS = 192


def log2_inv_upper(eps: Fraction, bits: int = LOG2_FRACTION_BITS) -> Fraction:
    """An upper bound on `log2(1 / eps)` as an exact rational, to `bits` fractional bits.

    The mantissa is squared bit by bit and rounded up to a fixed width each round, so the
    result stays an upper bound while the integers stay small.
    """
    if eps <= 0 or eps > 1:
        raise _refuse("rotation_epsilon", f"epsilon {eps} is outside (0, 1]")
    num, den = eps.denominator, eps.numerator  # 1 / eps
    whole = 0
    while num >= 2 * den:
        den *= 2
        whole += 1
    frac = Fraction(0)
    step = Fraction(1, 2)
    limit = 1 << _LOG2_MANTISSA_BITS
    for _ in range(bits):
        num, den = num * num, den * den
        if num >= 2 * den:
            den *= 2
            frac += step
        if den > limit:
            shift = den.bit_length() - _LOG2_MANTISSA_BITS
            num = -(-num >> shift)  # round the numerator up: keep an upper bound
            den >>= shift
        step /= 2
    return Fraction(whole) + frac + step


def t_per_rotation(rotations: int, *, family: str = overlays.FAMILY_ROSS_SELINGER,
                   pool: Fraction = ROTATION_POOL) -> Fraction:
    """T for one rotation when `rotations` of them share the pool: `a * log2(1/eps) + b`."""
    if rotations <= 0:
        raise _refuse("rotation_epsilon", "a per-rotation price needs at least one rotation")
    if family not in ROTATION_MODELS:
        raise _refuse("rotation_family", f"unknown synthesis family {family!r}")
    slope, intercept, norm = ROTATION_MODELS[family]
    eps = pool / rotations
    value = slope * log2_inv_upper(eps / norm) + intercept
    return max(value, Fraction(1))


@attrs.frozen
class Counts:
    """What the design costs, re-derived: qubits, Toffoli units, rotations and T."""

    q: int
    toffoli_and: int
    rotations: int
    t: Fraction
    rotations_by_family: Dict[str, int]
    gate_counts: GateCounts


def counts_for(document: Mapping[str, Any], *, pool: Fraction = ROTATION_POOL) -> Counts:
    """Cost the design: Qualtran counts per node, the fold's own laws across the tree."""
    built = build_design(document)
    gates = get_cost_value(built.bloq, QECGatesCost())
    units = int(gates.and_bloq) + int(gates.toffoli) + int(gates.cswap)
    by_family = {f: c for f, c in built.rotations.items() if c}
    total_rotations = sum(by_family.values())
    # Qualtran's own T for everything that is not a rotation: a conjunction compute, a
    # coherent Toffoli, a controlled swap. A measured uncompute appears as a measurement
    # and costs nothing, which is the whole point of writing the uncompute out. The
    # rotations are set aside here and priced per epsilon below.
    t = Fraction(int(attrs.evolve(gates, rotation=0).total_t_count()))
    for family, count in by_family.items():
        t += count * t_per_rotation(total_rotations, family=family, pool=pool)
    return Counts(built.widths.peak, units, total_rotations, t, by_family, gates)


# =============================================================================
# The cross-check
# =============================================================================


@attrs.frozen
class Delta:
    """Qualtran minus the receipt, field by field. Every zero is one agreement."""

    dQ: int
    dToffoli_plus_and: int
    dRot: int
    dT: Fraction

    @property
    def is_zero(self) -> bool:
        return (self.dQ, self.dToffoli_plus_and, self.dRot, self.dT) == (0, 0, 0, Fraction(0))


def _receipt_int(receipt: Mapping[str, Any], names: Sequence[str]) -> int:
    for name in names:
        if name in receipt and receipt[name] is not None:
            value = receipt[name]
            if isinstance(value, str) and value.isdigit():
                return int(value)
            if type(value) is int:
                return value
            raise _refuse("receipt_field", f"{name}={value!r} is not an integer")
    raise _refuse("receipt_field", f"the receipt carries none of {list(names)}")


def _receipt_rational(receipt: Mapping[str, Any], names: Sequence[str]) -> Fraction:
    for name in names:
        if name in receipt and receipt[name] is not None:
            value = receipt[name]
            if isinstance(value, str):
                return Fraction(value)
            if isinstance(value, (int, float)):
                return Fraction(value).limit_denominator(10**12)
            raise _refuse("receipt_field", f"{name}={value!r} is not a rational")
    raise _refuse("receipt_field", f"the receipt carries none of {list(names)}")


def crosscheck(document: Mapping[str, Any], receipt: Mapping[str, Any], *,
               pool: Fraction = ROTATION_POOL) -> Delta:
    """Compare the re-derived cost of a design against a receipt for the same design."""
    if not isinstance(receipt, Mapping):
        raise _refuse("receipt_field", "a receipt is a JSON object")
    body = receipt.get("cost") if isinstance(receipt.get("cost"), Mapping) else receipt
    counts = counts_for(document, pool=pool)
    return Delta(
        dQ=counts.q - _receipt_int(body, ("peak_qubits", "Q", "Q_live")),
        dToffoli_plus_and=counts.toffoli_and - _receipt_int(body, ("toffoli", "toffoli_and")),
        dRot=counts.rotations - _receipt_int(body, ("rotations",)),
        dT=counts.t - _receipt_rational(body, ("t_exact", "T")),
    )


__all__ = [
    "Built",
    "Counts",
    "DESIGN_TREE_SCHEMA",
    "Delta",
    "DesignSchema",
    "DesignTreeError",
    "LOG2_FRACTION_BITS",
    "NodeCtx",
    "PROVIDERS",
    "ParBloq",
    "PassThroughBloq",
    "ROTATION_MODELS",
    "ROTATION_MODEL_SOURCES",
    "ROTATION_POOL",
    "RepeatBloq",
    "SeqBloq",
    "TreeNodeBloq",
    "Widths",
    "bloq_for",
    "build_design",
    "counts_for",
    "crosscheck",
    "load_schema",
    "log2_inv_upper",
    "repo_root",
    "t_per_rotation",
    "widths_for",
]
