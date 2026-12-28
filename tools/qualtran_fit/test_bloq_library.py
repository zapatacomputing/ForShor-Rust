"""Tests for the offline Qualtran cross-check library over the design tree.

The library re-derives a design's cost from circuit structure, independently of the
Rust pricer. These tests pin the properties that make the re-derivation worth having:

  * no count formula is copied from the Rust side (AST scan);
  * the connector and overlay vocabularies are read from the schema, never retyped;
  * the small-width leaves really implement the unitary they claim;
  * a measured leaf's Kraus operators form a channel;
  * a design at the primary width costs without flattening the call graph.
"""
from __future__ import annotations

import ast
from fractions import Fraction
import math
from pathlib import Path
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
from qualtran_fit.bloqs import leaf_forms, overlays  # noqa: E402

REPO = WS
FORBIDDEN_IDENTIFIERS = ("_exact_gate_counts", "ts_per_rotation")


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


def _tree(root: dict, geometry: dict | None = None) -> dict:
    return {"schema": dtr.DESIGN_TREE_SCHEMA, "ok": True,
            "tree": {"schema": dtr.DESIGN_TREE_SCHEMA, "geometry": geometry, "root": root}}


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


class SmallWidthSemanticsTests(unittest.TestCase):
    def test_small_width_unitary(self) -> None:
        """Adder, QFT and phase-product leaves contract to their reference unitaries."""
        for w in (2, 3, 4):
            with self.subTest(width=w):
                add = leaf_forms.adder_leaf_bloq(w)
                u = add.decompose_bloq().tensor_contract()
                self.assertLessEqual(
                    float(np.linalg.norm(u - leaf_forms.adder_reference_unitary(w), ord=2)), 1e-12
                )

                qft = leaf_forms.qft_leaf_bloq(w)
                u = qft.decompose_bloq().tensor_contract()
                self.assertLessEqual(
                    float(np.linalg.norm(u - leaf_forms.qft_reference_unitary(w), ord=2)), 1e-12
                )

                leaf = leaf_forms.phase_leaf_bloq(w, w, angle_rad=math.pi / 16)
                u = leaf.decompose_bloq().tensor_contract()
                ref = leaf_forms.phase_leaf_reference_unitary(w, w, angle_rad=math.pi / 16)
                self.assertLessEqual(float(np.linalg.norm(u - ref, ord=2)), 1e-12)

    def test_call_graph_matches_the_built_circuit(self) -> None:
        """Each leaf's call graph is the tally of the circuit its builder wires."""
        for w in (2, 3, 4):
            for bloq in (
                leaf_forms.adder_leaf_bloq(w),
                leaf_forms.qft_leaf_bloq(w),
                leaf_forms.phase_leaf_bloq(w, w, angle_rad=math.pi / 16),
            ):
                with self.subTest(bloq=str(bloq)):
                    declared = get_cost_value(bloq, QECGatesCost())
                    built = get_cost_value(bloq.decompose_bloq(), QECGatesCost())
                    self.assertEqual(declared.total_t_and_ccz_count()["n_ccz"],
                                     built.total_t_and_ccz_count()["n_ccz"])
                    self.assertEqual(declared.rotation, built.rotation)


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
        scope = dtr.load_schema().overlay_scopes[0]
        kicked = _tree(_conn({"Overlay": {"scope": scope, "form": "catalytic"}}, leaf))
        under = dtr.counts_for(kicked)
        self.assertGreater(plain.rotations, 0)
        self.assertEqual(under.rotations, 0)
        self.assertGreater(under.toffoli_and, plain.toffoli_and)
        self.assertEqual(dtr.widths_for(kicked).live,
                         dtr.widths_for(_tree(leaf)).live + overlays.DEFAULT_CATALYST_BITS)

    def test_ancilla_free_kick_holds_no_carry_when_the_scope_is_not_kicked(self) -> None:
        scope = dtr.load_schema().overlay_scopes[0]

        def widths(kicked: bool) -> dtr.Widths:
            leaf = _node("pp.leaf", {"wx": 16, "wz": 16, "form": "uniform", "kicked": kicked})
            return dtr.widths_for(_tree(_conn({"Overlay": {"scope": scope, "form": "b2u"}}, leaf)))

        self.assertEqual(widths(False).peak, dtr.widths_for(_tree(_pp_leaf(16, 16))).peak)
        self.assertGreater(widths(True).peak, widths(False).peak)

    def test_measured_overlay_refused_under_control(self) -> None:
        schema = dtr.load_schema()
        form = schema.measured_forms[0]
        child = _pp_leaf(8, 8)
        tree = _tree(_conn({"Ctrl": {"controls": 1}},
                           _conn({"Overlay": {"scope": schema.overlay_scopes[0], "form": form}},
                                 child)))
        with self.assertRaises(dtr.DesignTreeError) as ctx:
            dtr.bloq_for(tree)
        self.assertEqual(ctx.exception.code, "design_tree_overlay_measured_ctrl")


class SymbolicScaleTests(unittest.TestCase):
    def test_symbolic_call_graph_n2048_no_flatten(self) -> None:
        """A design at the primary width costs from the call graph, never by flattening."""
        n = 2048
        band = _conn({"TreeNode": {"radix": 2, "frame": 64}},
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
        node = _conn({"TreeNode": {"radix": 2, "frame": frame}}, own, kid, kid, kid)
        inner = max(dtr.widths_for(_tree(own)).peak, dtr.widths_for(_tree(kid)).peak)
        self.assertEqual(dtr.widths_for(_tree(node)).peak, inner + frame)

    def test_controlled_cost_comes_from_the_provider(self) -> None:
        """Ctrl asks the provider for its controlled construction, never a wrapped body."""
        leaf = _pp_leaf(8, 8)
        plain = dtr.counts_for(_tree(leaf))
        ctrl = dtr.counts_for(_tree(_conn({"Ctrl": {"controls": 1}}, leaf)))
        direct = dtr.counts_for(_tree(_node("pp.leaf", {"wx": 8, "wz": 8, "form": "uniform",
                                                        "controlled": True})))
        self.assertEqual(ctrl.toffoli_and, direct.toffoli_and)
        self.assertNotEqual(ctrl.toffoli_and, plain.toffoli_and)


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

        tampered = dict(receipt, toffoli=receipt["toffoli"] - 7, peak_qubits=receipt["peak_qubits"] + 1)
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


if __name__ == "__main__":  # pragma: no cover
    unittest.main()
