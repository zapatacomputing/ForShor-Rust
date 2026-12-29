"""Tests for the offline Qualtran cross-check library over the design tree.

The library re-derives a design's cost from circuit structure, independently of the
Rust pricer. These tests pin the properties that make the re-derivation worth having:

  * no count formula is copied from the Rust side (AST scan);
  * the connector and overlay vocabularies are read from the schema, never retyped;
  * every leaf and every overlay costs exactly the circuit its builder wires, on every
    field of `QECGatesCost`, controlled and plain;
  * the small-width leaves really implement the unitary they claim;
  * uncompute is modelled, not discounted: a measured undo is free of T and a coherent
    one is not, and the difference comes out of the two circuits;
  * a measured leaf's Kraus operators form a channel;
  * an overlay reaches the nodes its scope names and nothing else;
  * a design at the primary width costs without flattening the call graph.
"""
from __future__ import annotations

import ast
from fractions import Fraction
import math
import os
from pathlib import Path
import re
import sys
import time
import unittest

import numpy as np

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent
WS = TOOLS.parent
for _p in (str(TOOLS), str(WS)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from qualtran.resource_counting import QECGatesCost, get_cost_value  # noqa: E402

from qualtran_fit import design_tree_reader as dtr  # noqa: E402
from qualtran_fit.bloqs import leaf_forms, overlays, qft, qrom_anf  # noqa: E402

REPO = WS
FORBIDDEN_IDENTIFIERS = ("_exact_gate_counts", "ts_per_rotation")

#: Where the Clifford+T scaling model lives, for the test that re-reads its coefficients.
#: Unset, that test checks the citations are well formed and leaves the values alone.
MODEL_ROOT_ENV = "FORSHOR_CLIFFORD_T_MODEL"


def _python_sources() -> list[Path]:
    """Every module of the library. This file is left out: it has to name what it bans."""
    here = Path(__file__).resolve()
    return sorted(
        p for p in HERE.rglob("*.py") if "__pycache__" not in p.parts and p.resolve() != here
    )


def _node(provider: str, params: dict | None = None, *, coherent: bool = True,
          adjointable: bool = True) -> dict:
    return {"Node": {"provider": provider, "params": params or {}, "coherent": coherent,
                     "adjointable": adjointable}}


def _conn(conn, *children: dict) -> dict:
    return {"Conn": {"conn": conn, "children": list(children)}}


def _pp_leaf(wx: int = 64, wz: int = 64, form: str = "uniform") -> dict:
    return _node("pp.leaf", {"wx": wx, "wz": wz, "form": form})


def _tree_node(arity: int, frame: int, *children: dict) -> dict:
    """A `TreeNode` connector, with its fields named as the schema names them."""
    arity_field, frame_field = dtr.load_schema().tree_node_fields
    return _conn({"TreeNode": {arity_field: arity, frame_field: frame}}, *children)


def _tree(root: dict, geometry: dict | None = None) -> dict:
    return {"schema": dtr.DESIGN_TREE_SCHEMA, "ok": True,
            "tree": {"schema": dtr.DESIGN_TREE_SCHEMA, "geometry": geometry, "root": root}}


def _whole_run_scope() -> str:
    """A scope that reaches every node beneath the overlay, whatever it is called."""
    for scope, kind in overlays.SCOPE_KINDS.items():
        if kind == overlays.SCOPE_WHOLE_RUN:
            return scope
    raise AssertionError("the schema declares no whole-run overlay scope")


def _module_scope() -> str:
    for scope, kind in overlays.SCOPE_KINDS.items():
        if kind == overlays.SCOPE_MODULE_SLOT:
            return scope
    raise AssertionError("the schema declares no module-slot overlay scope")


class NoCopiedFormulaTests(unittest.TestCase):
    def test_no_copied_count_formulas(self) -> None:
        """No module names an exact-gate-count table or a flat rate per rotation."""
        offenders: list[str] = []
        for path in _python_sources():
            tree = ast.parse(path.read_text(), filename=str(path))
            for node in ast.walk(tree):
                names: list[str] = []
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    names.append(node.name)
                elif isinstance(node, ast.Name):
                    names.append(node.id)
                elif isinstance(node, ast.Attribute):
                    names.append(node.attr)
                elif isinstance(node, ast.keyword) and node.arg:
                    names.append(node.arg)
                elif isinstance(node, ast.Constant) and isinstance(node.value, str):
                    names.append(node.value)
                for name in names:
                    for bad in FORBIDDEN_IDENTIFIERS:
                        if bad in name:
                            offenders.append(f"{path.relative_to(HERE)}:{node.lineno}:{name}")
        self.assertEqual(offenders, [])


class SchemaEnumTests(unittest.TestCase):
    def test_enums_from_schema(self) -> None:
        """Every vocabulary the reader uses equals the one the Rust schema declares."""
        schema_file = REPO / "crates" / "forshor-schema" / "src" / "design_tree.rs"
        text = schema_file.read_text()

        def declared(const: str) -> tuple[str, ...]:
            start = text.index(f"{const}:")
            body = text[start : text.index(";", start)]
            return tuple(part.split('"')[1] for part in body.split(",") if '"' in part)

        schema = dtr.load_schema()
        self.assertEqual(schema.overlay_forms, declared("OVERLAY_FORMS"))
        self.assertEqual(schema.overlay_scopes, declared("OVERLAY_SCOPES"))
        self.assertEqual(schema.module_slots, declared("MODULE_SLOTS"))
        self.assertEqual(schema.measured_forms, declared("MEASURED_FORMS"))
        self.assertEqual(
            tuple(schema.connector_tags),
            ("Seq", "Ctrl", "Adj", "Repeat", "Par", "TreeNode", "WindowStep", "Module", "Overlay"),
        )
        self.assertEqual(set(overlays.OVERLAY_BLOQS), set(schema.overlay_forms))
        self.assertEqual(set(leaf_forms.LEAF_FORM_BLOQS), set(schema.leaf_forms))
        self.assertEqual(set(overlays.MEASURED_OVERLAY_FORMS), set(schema.measured_forms))
        self.assertEqual(set(overlays.SCOPE_KINDS), set(schema.overlay_scopes))
        self.assertIn(leaf_forms.DEFAULT_LEAF_FORM, schema.leaf_forms)
        self.assertIn(leaf_forms.SIGNED_PRODUCT_FORM, schema.leaf_forms)

        # The reader must not carry its own copy of any of those words.
        source = ast.parse((HERE / "design_tree_reader.py").read_text())
        literals = {
            n.value
            for n in ast.walk(source)
            if isinstance(n, ast.Constant) and isinstance(n.value, str)
        }
        retyped = literals & (
            set(schema.overlay_forms) | set(schema.overlay_scopes) | set(schema.module_slots)
        )
        self.assertEqual(retyped, set())

    def test_tree_node_fields_come_from_the_schema(self) -> None:
        """The tree node's child-count field is read, not spelled out here or in the reader."""
        schema = dtr.load_schema()
        arity_field, frame_field = schema.tree_node_fields
        self.assertNotEqual(arity_field, frame_field)

        text = (REPO / "crates" / "forshor-schema" / "src" / "design_tree.rs").read_text()
        declared = re.search(r"TreeNode\s*\{([^}]*)\}", text)
        self.assertIsNotNone(declared)
        self.assertEqual(tuple(re.findall(r"(\w+)\s*:", declared.group(1))),
                         (arity_field, frame_field))

        # A tree whose payload uses the schema's current names is accepted and folded.
        own = _node("pp.band_own", {"n": 128, "scratch": 16})
        kid = _pp_leaf(32, 32)
        widths = dtr.widths_for(_tree(_tree_node(2, 48, own, kid, kid, kid)))
        self.assertGreater(widths.peak, 48)

        # The reader does not spell the field out: it asks the schema for the name.
        reader = (HERE / "design_tree_reader.py").read_text()
        self.assertNotIn(f'"{arity_field}"', reader)


class LeafCircuitTests(unittest.TestCase):
    """Every leaf costs the circuit it wires, on every field, controlled and plain."""

    def test_call_graph_matches_the_built_circuit(self) -> None:
        for controlled in (False, True):
            for bloq in leaf_forms.wired_leaves(controlled=controlled):
                with self.subTest(bloq=str(bloq), controlled=controlled):
                    declared = get_cost_value(bloq, QECGatesCost())
                    built = get_cost_value(bloq.decompose_bloq(), QECGatesCost())
                    self.assertEqual(declared, built)

    def test_overlay_call_graph_matches_the_built_circuit(self) -> None:
        for bloq in (
            overlays.CatalyticKickBloq(4, 2),
            overlays.AncillaFreeKickBloq(4, 2),
            overlays.AncillaFreeKickBloq(3, 1, resident=True),
            overlays.MeasuredFixupBloq(3, overlays.MEASURED_OVERLAY_FORMS[0]),
        ):
            with self.subTest(bloq=str(bloq)):
                self.assertEqual(get_cost_value(bloq, QECGatesCost()),
                                 get_cost_value(bloq.decompose_bloq(), QECGatesCost()))

    def test_small_width_unitary(self) -> None:
        """Each leaf with a stated semantics contracts to the unitary it states."""
        angle = math.pi / 16
        for w in (2, 3, 4):
            for bloq in (
                leaf_forms.adder_leaf_bloq(w),
                leaf_forms.qft_leaf_bloq(w),
                leaf_forms.qft_leaf_bloq(w, inverse=True),
                leaf_forms.phase_leaf_bloq(w, w, angle_rad=angle),
                leaf_forms.NegationLeafBloq(w),
                leaf_forms.HrsSignedLeafBloq(w),
            ):
                with self.subTest(bloq=str(bloq)):
                    u = bloq.decompose_bloq().tensor_contract()
                    ref = bloq.reference_unitary()
                    self.assertLessEqual(float(np.linalg.norm(u - ref, ord=2)), 1e-12)

        for wx, wz, signed in ((2, 2, False), (3, 2, False), (2, 2, True), (3, 2, True),
                               (2, 3, True), (1, 2, True)):
            for controlled in (False, True):
                bloq = leaf_forms.product_leaf_bloq(wx, wz, angle_rad=angle, signed=signed,
                                                    controlled=controlled)
                with self.subTest(bloq=str(bloq)):
                    u = bloq.decompose_bloq().tensor_contract()
                    self.assertLessEqual(
                        float(np.linalg.norm(u - bloq.reference_unitary(), ord=2)), 1e-12
                    )

        for controlled in (False, True):
            sliced = leaf_forms.SlicedAdderSplitBloq(3, (0, 1, 2), controlled=controlled)
            with self.subTest(bloq=str(sliced)):
                self.assertLessEqual(
                    float(np.linalg.norm(sliced.decompose_bloq().tensor_contract()
                                         - sliced.reference_unitary(), ord=2)), 1e-12
                )

    def test_controlled_sliced_adder_costs_more_than_its_body(self) -> None:
        body = leaf_forms.SlicedAdderSplitBloq(4, (0, 2))
        ctrl = leaf_forms.SlicedAdderSplitBloq(4, (0, 2), controlled=True)
        cost_body = get_cost_value(body, QECGatesCost())
        cost_ctrl = get_cost_value(ctrl, QECGatesCost())
        self.assertGreater(cost_ctrl.total_t_count(), cost_body.total_t_count())
        self.assertEqual(get_cost_value(ctrl.decompose_bloq(), QECGatesCost()), cost_ctrl)

    def test_signed_product_is_the_twos_complement_product(self) -> None:
        """The signed leaf phases the true signed product, which differs from the unsigned one."""
        angle = math.pi / 16
        for wx, wz in ((2, 2), (3, 2)):
            signed = leaf_forms.product_leaf_bloq(wx, wz, angle_rad=angle, signed=True)
            plain = leaf_forms.product_leaf_bloq(wx, wz, angle_rad=angle)
            diag = np.diag(signed.reference_unitary())
            for xv in range(1 << wx):
                for zv in range(1 << wz):
                    sx = xv - (1 << wx) if xv >> (wx - 1) else xv
                    sz = zv - (1 << wz) if zv >> (wz - 1) else zv
                    expect = np.exp(1j * float(signed.angle) * sx * sz)
                    self.assertAlmostEqual(diag[(xv << wz) | zv], expect, places=12)
            self.assertFalse(np.allclose(diag, np.diag(plain.reference_unitary())))
        # The signed circuit pays for its two sign corrections: a controlled adder each.
        for wx, wz in ((3, 2), (8, 5)):
            s_cost = get_cost_value(leaf_forms.product_leaf_bloq(wx, wz, signed=True),
                                    QECGatesCost())
            u_cost = get_cost_value(leaf_forms.product_leaf_bloq(wx, wz), QECGatesCost())
            self.assertGreater(int(s_cost.and_bloq), int(u_cost.and_bloq))

    def test_catalytic_kick_matches_signed_and_unsigned_reference(self) -> None:
        """`gradient += x*z (mod 2^catalyst_bits)`, including a catalyst wider than the product.

        Past the product's own width the kick must carry (unsigned) or sign-extend (signed)
        into the gradient's high bits; adding only the low product bits drops both.
        """
        for wx, wz, cb, signed, controlled in (
            (2, 2, 3, True, False), (2, 2, 4, True, False), (2, 2, 5, True, False),
            (2, 1, 4, True, False), (2, 2, 5, False, False), (2, 1, 3, True, True),
            (1, 2, 4, True, True),
        ):
            with self.subTest(wx=wx, wz=wz, cb=cb, signed=signed, controlled=controlled):
                bloq = leaf_forms.CatalyticProductLeafBloq(
                    wx, wz, catalyst_bits=cb, signed=signed, controlled=controlled)
                u = bloq.decompose_bloq().tensor_contract()
                n = wx + wz + cb + int(controlled)
                self.assertEqual(u.shape, (1 << n, 1 << n))
                for col in range(1 << n):
                    c = (col >> (wx + wz + cb)) if controlled else 1
                    xv = (col >> (wz + cb)) & ((1 << wx) - 1)
                    zv = (col >> cb) & ((1 << wz) - 1)
                    g = col & ((1 << cb) - 1)
                    sx = xv - (1 << wx) if signed and xv >> (wx - 1) else xv
                    sz = zv - (1 << wz) if signed and zv >> (wz - 1) else zv
                    row = ((col >> cb) << cb) | ((g + (sx * sz if c else 0)) % (1 << cb))
                    self.assertAlmostEqual(abs(u[row, col]), 1.0, places=9,
                                           msg=f"column {col}")

    def test_signed_comparator_is_a_signed_comparison(self) -> None:
        """The leaf's reference is checked against a classical oracle, and the circuit to it."""
        w = 2
        for controlled in (False, True):
            bloq = leaf_forms.HrsSignedLeafBloq(w, controlled=controlled)
            ref = bloq.reference_unitary()
            block = (1 << w) * (1 << w) * 2
            off = block if controlled else 0
            for xv in range(1 << w):
                for yv in range(1 << w):
                    sx = xv - (1 << w) if xv >> (w - 1) else xv
                    sy = yv - (1 << w) if yv >> (w - 1) else yv
                    for f in range(2):
                        col = off + ((xv << (w + 1)) | (yv << 1) | f)
                        out = int(np.argmax(np.abs(ref[:, col])))
                        self.assertEqual(out & 1, f ^ int(sx < sy))
            u = bloq.decompose_bloq().tensor_contract()
            self.assertLessEqual(float(np.linalg.norm(u - ref, ord=2)), 1e-12)
        body = get_cost_value(leaf_forms.HrsSignedLeafBloq(8), QECGatesCost())
        ctrl = get_cost_value(leaf_forms.HrsSignedLeafBloq(8, controlled=True), QECGatesCost())
        self.assertEqual(int(body.and_bloq), 2 * 8 - 1)
        self.assertGreater(ctrl.total_t_count(), body.total_t_count())

    def test_controlled_leaves_are_their_own_circuit(self) -> None:
        """A controlled leaf contracts to the controlled unitary, not to the body's."""
        for bloq in (
            leaf_forms.adder_leaf_bloq(3, controlled=True),
            leaf_forms.qft_leaf_bloq(3, controlled=True),
            leaf_forms.NegationLeafBloq(3, controlled=True),
            leaf_forms.HrsSignedLeafBloq(3, controlled=True),
        ):
            with self.subTest(bloq=str(bloq)):
                u = bloq.decompose_bloq().tensor_contract()
                ref = bloq.reference_unitary()
                self.assertLessEqual(float(np.linalg.norm(u - ref, ord=2)), 1e-12)
                half = ref.shape[0] // 2
                # The zero branch really is the identity, which is what makes it a control.
                self.assertLessEqual(
                    float(np.linalg.norm(u[:half, :half] - np.eye(half), ord=2)), 1e-12
                )

    def test_controlled_negation_matches_ctrl_body_and_explains_equal_t(self) -> None:
        """Controlled negation is unitary-equivalent to `ctrl(body)` and explains why T ties body.

        Uncontrolled `Negate(QUInt(w))` decomposes into `BitwiseNot` (w X gates) followed by
        `AddK(QUInt(w), k=1)`, which allocates a w-qubit constant register, loads 1 with an X
        gate, runs an uncontrolled w-bit `Add`, and unloads/frees the register (`w - 1` `And`s).
        Controlled `NegationLeafBloq` replaces the w X gates of `BitwiseNot` with w CNOTs from
        `ctrl`, and replaces the X load/unload of the +1 constant register with 2 CNOTs from
        `ctrl` around the same uncontrolled `Add(QUInt(w))` (when `ctrl=0` the addend is 0 so
        `Add` is the identity). Thus `and_bloq` (`w - 1`), `total_t_count` (`4*(w - 1)`), and
        even `clifford` (`8*(w - 1)`) equal the uncontrolled body's exactly, while the live and
        peak qubit counts increase to hold `ctrl` and the controlled increment's addend register.
        """
        for w in (2, 3, 4):
            body = leaf_forms.NegationLeafBloq(w, controlled=False)
            ctrl = leaf_forms.NegationLeafBloq(w, controlled=True)
            u_body = body.decompose_bloq().tensor_contract()
            u_ctrl = ctrl.decompose_bloq().tensor_contract()
            dim = 1 << w
            ctrl_of_body = np.block([
                [np.eye(dim, dtype=np.complex128), np.zeros((dim, dim), dtype=np.complex128)],
                [np.zeros((dim, dim), dtype=np.complex128), u_body],
            ])
            self.assertLessEqual(float(np.linalg.norm(u_ctrl - ctrl_of_body, ord=2)), 1e-12)
            self.assertLessEqual(float(np.linalg.norm(u_ctrl - ctrl.reference_unitary(), ord=2)), 1e-12)
            c_body = get_cost_value(body, QECGatesCost())
            c_ctrl = get_cost_value(ctrl, QECGatesCost())
            self.assertEqual(c_ctrl, get_cost_value(ctrl.decompose_bloq(), QECGatesCost()))
            self.assertEqual(int(c_ctrl.and_bloq), w - 1)
            self.assertEqual(c_ctrl.total_t_count(), c_body.total_t_count())
            self.assertEqual(int(c_ctrl.clifford), int(c_body.clifford))
            self.assertGreater(ctrl.widths[0], body.widths[0])
            self.assertGreater(ctrl.widths[1], body.widths[1])

    def test_product_leaf_and_count_is_the_compositions(self) -> None:
        """`and_pairs_per_pass` is the circuit's own tally, not a number from elsewhere."""
        for wx, wz in ((2, 2), (3, 2), (8, 5)):
            bloq = leaf_forms.product_leaf_bloq(wx, wz)
            with self.subTest(wx=wx, wz=wz):
                self.assertEqual(bloq.and_pairs_per_pass, 2 * wx * wz - max(wx, wz))
                if wx + wz <= 6:
                    built = get_cost_value(bloq.decompose_bloq(), QECGatesCost())
                    # Forward and backward pass, each paying its own conjunctions.
                    self.assertEqual(int(built.and_bloq), 2 * bloq.and_pairs_per_pass)


class ControlledProviderTests(unittest.TestCase):
    """Under `Ctrl` every provider builds its own controlled circuit, or refuses."""

    def _ctrl(self, node: dict) -> dtr.Counts:
        return dtr.counts_for(_tree(_conn({"Ctrl": {"controls": 1}}, node)))

    def test_controlled_cost_comes_from_the_provider(self) -> None:
        leaf = _pp_leaf(8, 8)
        plain = dtr.counts_for(_tree(leaf))
        ctrl = self._ctrl(leaf)
        direct = dtr.counts_for(_tree(_node("pp.leaf", {"wx": 8, "wz": 8, "form": "uniform",
                                                        "controlled": True})))
        self.assertEqual(ctrl.toffoli_and, direct.toffoli_and)
        self.assertNotEqual(ctrl.rotations, plain.rotations)

    def test_every_controllable_provider_builds_its_controlled_circuit(self) -> None:
        for node in (
            _node("adder.template", {"width": 32}),
            _node("adder.sliced", {"width": 64, "shifts": [0, 8]}),
            _node("negate.template", {"width": 32}),
            _node("qft.exact", {"width": 32}),
            _node("pp.band_own", {"n": 128, "scratch": 16}),
            _node("hrs.signed_leaf", {"width": 32}),
            _node("lookup.unary", {"address_bits": 4, "data_bits": 2, "measured": False}),
        ):
            provider = node["Node"]["provider"]
            with self.subTest(provider=provider):
                plain = dtr.counts_for(_tree(node))
                ctrl = self._ctrl(node)
                self.assertNotEqual(
                    (ctrl.toffoli_and, ctrl.rotations, ctrl.q),
                    (plain.toffoli_and, plain.rotations, plain.q),
                    f"{provider} charges the body's price under a control",
                )
                # A controlled negation swaps the body's X gates for CNOTs onto the same
                # adder, so its T and Clifford count tie the body's exactly; the control and
                # its addend register still make it strictly larger in qubits.
                self.assertGreater(
                    (ctrl.t, int(ctrl.gate_counts.clifford), ctrl.q),
                    (plain.t, int(plain.gate_counts.clifford), plain.q),
                    f"{provider}: controlled cost not above body")

    def test_providers_without_a_controlled_circuit_refuse(self) -> None:
        for node, code in (
            (_node("lookup.unary", {"address_bits": 4, "data_bits": 2, "measured": True}),
             "design_tree_ctrl_incoherent"),
        ):
            with self.subTest(provider=node["Node"]["provider"]):
                with self.assertRaises(dtr.DesignTreeError) as ctx:
                    self._ctrl(node)
                self.assertEqual(ctx.exception.code, code)


class UncomputeAccountingTests(unittest.TestCase):
    """Uncompute is part of the circuit, and its T follows from which undo was built."""

    def test_measured_undo_is_free_of_t_and_a_coherent_one_is_not(self) -> None:
        a = 4
        measured = dtr.counts_for(_tree(
            _node("lookup.unary", {"address_bits": a, "data_bits": 1, "measured": True})))
        coherent = dtr.counts_for(_tree(
            _node("lookup.unary", {"address_bits": a, "data_bits": 1, "measured": False})))
        pairs = (1 << a) - 2
        # Measured: one conjunction per pair, its undo a measurement, so four T a pair.
        self.assertEqual(int(measured.gate_counts.and_bloq), pairs)
        self.assertEqual(int(measured.gate_counts.measurement), pairs)
        self.assertEqual(measured.t, Fraction(4 * pairs))
        # Coherent: the undo is a second Toffoli and is charged like the first.
        self.assertEqual(int(coherent.gate_counts.toffoli), 2 * pairs)
        self.assertEqual(coherent.t, 2 * measured.t)

    def test_no_dial_sets_what_a_conjunction_costs(self) -> None:
        """There is no per-Toffoli knob to turn: the gates decide."""
        import inspect

        for fn in (dtr.counts_for, dtr.crosscheck):
            self.assertEqual(
                [p for p in inspect.signature(fn).parameters if "toffoli" in p], []
            )


class MeasuredChannelTests(unittest.TestCase):
    def test_measured_bloq_kraus_complete(self) -> None:
        """The measured overlay's Kraus operators satisfy sum(E^dag E) == I."""
        for form in dtr.load_schema().measured_forms:
            with self.subTest(form=form):
                kraus = overlays.measured_kraus_operators(form, width=2)
                dim = kraus[0].shape[0]
                total = sum(k.conj().T @ k for k in kraus)
                self.assertLessEqual(
                    float(np.linalg.norm(total - np.eye(dim), ord=2)), 1e-12
                )

    def test_catalytic_overlay_turns_no_rotation(self) -> None:
        """Under the catalytic overlay the taps kick a resident gradient instead."""
        leaf = _pp_leaf(16, 16)
        plain = dtr.counts_for(_tree(leaf))
        kicked = _tree(_conn({"Overlay": {"scope": _whole_run_scope(), "form": "catalytic"}},
                             leaf))
        under = dtr.counts_for(kicked)
        self.assertGreater(plain.rotations, 0)
        self.assertEqual(under.rotations, 0)
        self.assertGreater(under.toffoli_and, plain.toffoli_and)
        self.assertEqual(dtr.widths_for(kicked).live,
                         dtr.widths_for(_tree(leaf)).live + overlays.DEFAULT_CATALYST_BITS)

    def test_measured_overlay_refused_under_control(self) -> None:
        schema = dtr.load_schema()
        form = schema.measured_forms[0]
        child = _pp_leaf(8, 8)
        tree = _tree(_conn({"Ctrl": {"controls": 1}},
                           _conn({"Overlay": {"scope": _whole_run_scope(), "form": form}},
                                 child)))
        with self.assertRaises(dtr.DesignTreeError) as ctx:
            dtr.bloq_for(tree)
        self.assertEqual(ctx.exception.code, "design_tree_overlay_measured_ctrl")


class OverlayScopeTests(unittest.TestCase):
    """An overlay reaches the nodes its scope names, and says so when it cannot."""

    def test_module_scope_reaches_only_that_module(self) -> None:
        schema = dtr.load_schema()
        scope = _module_scope()
        other = next(s for s in schema.module_slots if s != scope)
        leaf = _pp_leaf(16, 16)
        plain = dtr.counts_for(_tree(leaf))

        inside = dtr.counts_for(_tree(
            _conn({"Overlay": {"scope": scope, "form": "catalytic"}},
                  _conn({"Module": {"slot": scope}}, leaf))))
        outside = dtr.counts_for(_tree(
            _conn({"Overlay": {"scope": scope, "form": "catalytic"}},
                  _conn({"Module": {"slot": other}}, leaf))))

        self.assertEqual(inside.rotations, 0)
        self.assertGreater(inside.toffoli_and, plain.toffoli_and)
        self.assertEqual(outside.rotations, plain.rotations)
        self.assertEqual(outside.toffoli_and, plain.toffoli_and)

    def test_a_scope_the_tree_cannot_place_is_refused(self) -> None:
        schema = dtr.load_schema()
        unplaceable = [s for s in schema.overlay_scopes
                       if overlays.SCOPE_KINDS[s] == overlays.SCOPE_REGISTER_ROLE]
        self.assertTrue(unplaceable)
        for scope in unplaceable:
            with self.subTest(scope=scope):
                tree = _tree(_conn({"Overlay": {"scope": scope, "form": "catalytic"}},
                                   _pp_leaf(16, 16)))
                with self.assertRaises(dtr.DesignTreeError) as ctx:
                    dtr.counts_for(tree)
                self.assertEqual(ctx.exception.code, overlays.OVERLAY_SCOPE_UNPLACEABLE)

    def test_nested_overlays_are_refused_rather_than_guessed(self) -> None:
        scope = _whole_run_scope()
        tree = _tree(_conn({"Overlay": {"scope": scope, "form": "catalytic"}},
                           _conn({"Overlay": {"scope": scope, "form": "b2u"}},
                                 _pp_leaf(16, 16))))
        with self.assertRaises(dtr.DesignTreeError) as ctx:
            dtr.counts_for(tree)
        self.assertEqual(ctx.exception.code, overlays.OVERLAY_NESTED)

    def test_the_kick_holds_its_carries_only_where_it_reaches(self) -> None:
        """Carries are held where the overlay applies, and nowhere else."""
        schema = dtr.load_schema()
        scope = _module_scope()
        other = next(s for s in schema.module_slots if s != scope)
        leaf = _pp_leaf(16, 16)
        bare = dtr.widths_for(_tree(leaf)).peak

        def peak(slot: str) -> int:
            return dtr.widths_for(_tree(
                _conn({"Overlay": {"scope": scope, "form": "b2u"}},
                      _conn({"Module": {"slot": slot}}, leaf)))).peak

        self.assertEqual(peak(other), bare)
        self.assertGreater(peak(scope), bare)


class SymbolicScaleTests(unittest.TestCase):
    def test_symbolic_call_graph_n2048_no_flatten(self) -> None:
        """A design at the primary width costs from the call graph, never by flattening."""
        n = 2048
        band = _tree_node(2, 64,
                          _node("pp.band_own", {"n": n, "scratch": 64}),
                          _pp_leaf(65, 65), _pp_leaf(65, 65), _pp_leaf(65, 65))
        root = _conn("Seq",
                     _conn({"Repeat": {"count": 2 * n}},
                           _conn({"Ctrl": {"controls": 1}}, band)),
                     _node("negate.template", {"width": n}))
        tree = _tree(root)

        started = time.monotonic()
        bloq = dtr.bloq_for(tree)
        counts = get_cost_value(bloq, QECGatesCost())
        elapsed = time.monotonic() - started
        self.assertLess(elapsed, 60.0)
        self.assertGreater(counts.and_bloq + counts.toffoli, 0)
        self.assertGreater(counts.rotation, 0)

        # The same numbers must come out of the library's own fold.
        folded = dtr.counts_for(tree)
        self.assertEqual(folded.toffoli_and, counts.and_bloq + counts.toffoli + counts.cswap)
        self.assertEqual(folded.rotations, counts.rotation)

        # Nothing was expanded: ten times the repeats costs ten times as much, and takes
        # no longer to work out. A flattened call graph could do neither.
        wider = _tree(_conn("Seq",
                            _conn({"Repeat": {"count": 20 * n}},
                                  _conn({"Ctrl": {"controls": 1}}, band)),
                            _node("negate.template", {"width": n})))
        started = time.monotonic()
        wide_counts = get_cost_value(dtr.bloq_for(wider), QECGatesCost())
        self.assertLess(time.monotonic() - started, elapsed + 5.0)
        self.assertEqual(wide_counts.rotation, 10 * counts.rotation)


class FoldLawTests(unittest.TestCase):
    def test_parallel_peak_is_not_a_sum(self) -> None:
        a = _pp_leaf(8, 8)
        b = _pp_leaf(16, 16)
        par = dtr.widths_for(_tree(_conn("Par", a, b)))
        wa = dtr.widths_for(_tree(a))
        wb = dtr.widths_for(_tree(b))
        self.assertEqual(par.peak, max(wa.peak + wb.live, wb.peak + wa.live))
        self.assertEqual(par.live, wa.live + wb.live)
        self.assertLess(par.peak, wa.peak + wb.peak)

    def test_tree_node_peak_adds_the_frame(self) -> None:
        own = _node("pp.band_own", {"n": 128, "scratch": 16})
        kid = _pp_leaf(32, 32)
        frame = 48
        node = _tree_node(2, frame, own, kid, kid, kid)
        inner = max(dtr.widths_for(_tree(own)).peak, dtr.widths_for(_tree(kid)).peak)
        self.assertEqual(dtr.widths_for(_tree(node)).peak, inner + frame)


class RotationPricingTests(unittest.TestCase):
    def test_rotations_are_priced_per_epsilon(self) -> None:
        """T per rotation follows the Clifford+T model at eps = pool / R, never a flat rate."""
        few = dtr.t_per_rotation(1_000)
        many = dtr.t_per_rotation(1_000_000_000)
        self.assertGreater(many, few)
        self.assertGreater(few, 10)
        pool = dtr.ROTATION_POOL
        eps = pool / 1_000_000
        expected = Fraction(3075, 1000) * dtr.log2_inv_upper(eps) + Fraction(86, 100)
        self.assertAlmostEqual(float(dtr.t_per_rotation(1_000_000)), float(expected), places=6)

    def test_a_tap_too_fine_to_write_down_is_still_a_rotation(self) -> None:
        """A leaf turns one rotation per accumulator bit, however fine the angle is."""
        for wx, wz in ((8, 8), (64, 64), (2048, 2048)):
            with self.subTest(wx=wx, wz=wz):
                bloq = leaf_forms.product_leaf_bloq(wx, wz)
                self.assertEqual(int(get_cost_value(bloq, QECGatesCost()).rotation), wx + wz)
        tiny = leaf_forms.phase_gate(leaf_forms.MIN_FLOAT_EXPONENT / 2)
        self.assertEqual(int(get_cost_value(tiny, QECGatesCost()).rotation), 1)

    def test_rotation_coefficients_cite_their_source(self) -> None:
        """Every family's pair names the file and line it was taken from, and matches it."""
        self.assertEqual(set(dtr.ROTATION_MODEL_SOURCES), set(dtr.ROTATION_MODELS))
        root = os.environ.get(MODEL_ROOT_ENV)
        for family, (rel, line_no, const) in dtr.ROTATION_MODEL_SOURCES.items():
            slope, intercept, _norm = dtr.ROTATION_MODELS[family]
            with self.subTest(family=family):
                self.assertTrue(rel.endswith(".py") and line_no > 0 and const.isupper())
                if not root:
                    continue
                path = Path(root) / rel
                if not path.exists():
                    continue
                lines = path.read_text().splitlines()
                self.assertLessEqual(line_no, len(lines))
                line = lines[line_no - 1]
                self.assertIn(const, line)
                declared = tuple(Fraction(str(v)) for v in
                                 re.findall(r"-?\d+\.\d+|-?\d+", line.split("=", 1)[1]))
                self.assertEqual(declared, (slope, intercept))


class CrosscheckTests(unittest.TestCase):
    def test_crosscheck_reports_every_difference(self) -> None:
        tree = _tree(_conn("Seq", _pp_leaf(16, 16), _node("negate.template", {"width": 16})))
        counts = dtr.counts_for(tree)
        receipt = {
            "peak_qubits": counts.q,
            "toffoli": counts.toffoli_and,
            "rotations": counts.rotations,
            "t_exact": f"{counts.t.numerator}/{counts.t.denominator}",
        }
        zero = dtr.crosscheck(tree, receipt)
        self.assertEqual((zero.dQ, zero.dToffoli_plus_and, zero.dRot), (0, 0, 0))
        self.assertEqual(zero.dT, 0)

        tampered = dict(receipt, toffoli=receipt["toffoli"] - 7,
                        peak_qubits=receipt["peak_qubits"] + 1)
        delta = dtr.crosscheck(tree, tampered)
        self.assertEqual(delta.dToffoli_plus_and, 7)
        self.assertEqual(delta.dQ, -1)


class LookupPricingTests(unittest.TestCase):
    def test_unary_lookup_priced_to_the_built_circuit(self) -> None:
        for a in (2, 3, 4):
            with self.subTest(address_bits=a):
                measured = leaf_forms.unary_lookup_leaf(a, data_bits=1, measured=True)
                coherent = leaf_forms.unary_lookup_leaf(a, data_bits=1, measured=False)
                self.assertEqual(get_cost_value(measured.bloq, QECGatesCost()).and_bloq,
                                 (1 << a) - 2)
                self.assertEqual(get_cost_value(coherent.bloq, QECGatesCost()).toffoli,
                                 (1 << (a + 1)) - 4)
                self.assertEqual(measured.peak - measured.live, a - 1)

    def test_table_lookup_walks_the_same_tree(self) -> None:
        """The table-driven lookup pays for the same walk, and still reads the table."""
        table = (3, 1, 6, 4, 2, 7, 0, 5)
        for mode, field, expected in (
            ("clean_reversible_bennett", "toffoli", (1 << 4) - 4),
            ("measurement_phase_fixup", "and_bloq", (1 << 3) - 2),
        ):
            with self.subTest(mode=mode):
                bloq = qrom_anf.UnaryQromBloq(address_bits=3, data_bits=3, table=table,
                                              uncompute_mode=mode)
                declared = get_cost_value(bloq, QECGatesCost())
                built = get_cost_value(bloq.decompose_bloq(), QECGatesCost())
                self.assertEqual(declared, built)
                self.assertEqual(int(getattr(declared, field)), expected)
                self.assertEqual(bloq.selector_ancillas, 2)
                self.assertTrue(bloq.verify_small_width_unitary_or_kraus()["passed"])


class LinearQftConstructionTests(unittest.TestCase):
    """The linear-size QFT prices the circuit it wires, and refuses what it does not."""

    def test_streamed_mode_costs_its_own_construction(self) -> None:
        for width, block in ((4, 2), (5, 2), (6, 3)):
            for inverse in (False, True):
                bloq = qft.MbLinearQftBloq(width=width, block_size=block, inverse=inverse)
                with self.subTest(width=width, block=block, inverse=inverse):
                    self.assertEqual(get_cost_value(bloq, QECGatesCost()),
                                     get_cost_value(bloq.decompose_bloq(), QECGatesCost()))
                    self.assertTrue(bloq.verify_small_width_unitary_or_kraus()["passed"])

    def test_cross_block_phases_are_paid_for(self) -> None:
        """The phases between neighbouring blocks are in the construction and in the bill."""
        from qualtran.resource_counting import SympySymbolAllocator

        two_blocks = qft.MbLinearQftBloq(width=6, block_size=2)
        ops = [op for op in two_blocks._construction() if op[0] == "cp"]
        within = 3 * 1  # one cell inside each of the three blocks
        across = 2 * (2 * 2)  # a cell per pair of wires between neighbouring blocks
        self.assertEqual(len(ops), within + across)
        counts = two_blocks.build_call_graph(SympySymbolAllocator())
        phases = sum(n for bloq, n in counts.items() if "CZ" in str(type(bloq).__name__))
        self.assertEqual(phases, len(ops))

    def test_an_unconstructed_mode_is_refused_not_estimated(self) -> None:
        bloq = qft.MbLinearQftBloq(width=8, block_size=4, mode="batch_breeding",
                                   rng_stream_id="stream", truncation_window_w0=8,
                                   batch_size_m=8)
        with self.assertRaises(NotImplementedError):
            get_cost_value(bloq, QECGatesCost())
        with self.assertRaises(NotImplementedError):
            bloq.to_verified_ir()


if __name__ == "__main__":  # pragma: no cover
    unittest.main()
