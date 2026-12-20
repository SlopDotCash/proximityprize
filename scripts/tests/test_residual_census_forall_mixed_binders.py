"""A `∀` binder part mixes bracketed binders and bare identifiers.

Lean's `∀` parser is `many1 (binderIdent <|> bracketedBinder)` followed
by an optional `: type` for the bare identifiers (`Lean/Parser/Term.lean`),
so `∀ (a : Nat) h : False, FooResidual a` binds `h` as well.  The census
read only the bracketed groups when any were present, dropping `h`: the
provider, whose conclusion holds only under the empty-typed `h`, read as
uniform and discharged its residual.  Bare names were also split with
`str.split()`, so a quoted name containing a space (`«a b»`) or a colon
(`«x:y»`) broke into pieces, and a named argument `(«x:y» := v)` read as
a positional argument because the name pattern stopped at the colon.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import residual_census as rc


def census(source: str):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "Probe.lean").write_text(source, encoding="utf-8")
        decls, residuals, _near = rc.collect(root)
        rc.find_providers(decls, residuals)
    return [
        (
            r["name"],
            r["status"],
            [(p["name"], p["verdict"]) for p in r["providers"]],
        )
        for r in residuals
    ]


class ForallMixedBindersTest(unittest.TestCase):
    def test_mixed_binder_provider_is_conditional(self):
        self.assertEqual(
            census(
                "def FooResidual (n : Nat) : Prop := n = n\n"
                "theorem foo : ∀ (a : Nat) h : False, FooResidual a := fun a h => h.elim\n"
            ),
            [("FooResidual", "open", [("foo", "conditional")])],
        )

    def test_bracketed_only_provider_stays_conditional(self):
        self.assertEqual(
            census(
                "def FooResidual (n : Nat) : Prop := n = n\n"
                "theorem foo : ∀ (a : Nat) (h : False), FooResidual a := fun a h => h.elim\n"
            ),
            [("FooResidual", "open", [("foo", "conditional")])],
        )

    def test_mixed_binders_keep_source_order_and_types(self):
        self.assertEqual(
            rc.forall_binders("b (a : Nat) : Nat"),
            (
                [
                    {"opener": "(", "name": "b", "type": "Nat"},
                    {"opener": "(", "name": "a", "type": "Nat"},
                ],
                [],
            ),
        )
        self.assertEqual(
            rc.forall_binders("(a : Nat) h : False"),
            (
                [
                    {"opener": "(", "name": "a", "type": "Nat"},
                    {"opener": "(", "name": "h", "type": "False"},
                ],
                [],
            ),
        )

    def test_quoted_bare_names_stay_whole(self):
        self.assertEqual(
            rc.forall_binders("«a b» : Nat"),
            ([{"opener": "(", "name": "«a b»", "type": "Nat"}], []),
        )
        self.assertEqual(
            rc.forall_binders("«x:y» : Nat"),
            ([{"opener": "(", "name": "«x:y»", "type": "Nat"}], []),
        )
        self.assertEqual(
            rc.forall_binders("«a b» ∈ s"),
            ([{"opener": "(", "name": "«a b»", "type": ""}], ["«a b» ∈ s"]),
        )
        atoms = rc.conclusion_atoms("∀ «a b» : Nat, FooResidual «a b»")
        self.assertEqual(
            [e["name"] for e in atoms[0]["binders"]],
            ["«a b»"],
        )

    def test_underscore_leading_bare_names_stay_whole(self):
        self.assertEqual(
            rc.forall_binders("_h : False"),
            ([{"opener": "(", "name": "_h", "type": "False"}], []),
        )
        self.assertEqual(
            rc.forall_binders("(a : Nat) _h : False"),
            (
                [
                    {"opener": "(", "name": "a", "type": "Nat"},
                    {"opener": "(", "name": "_h", "type": "False"},
                ],
                [],
            ),
        )
        self.assertEqual(
            rc.forall_binders("_x1 y : Nat"),
            (
                [
                    {"opener": "(", "name": "_x1", "type": "Nat"},
                    {"opener": "(", "name": "y", "type": "Nat"},
                ],
                [],
            ),
        )
        # A lone anonymous binder still reads as one `_` entry.
        self.assertEqual(
            rc.forall_binders("_ : False"),
            ([{"opener": "(", "name": "_", "type": "False"}], []),
        )
        # End to end: the underscore hypothesis makes the provider
        # conditional exactly once, with no phantom second binder.
        self.assertEqual(
            census(
                "def FooResidual (n : Nat) : Prop := n = n\n"
                "theorem foo : ∀ (a : Nat) _h : False, FooResidual a := by simp\n"
            ),
            [("FooResidual", "open", [("foo", "conditional")])],
        )

    def test_named_argument_quoted_name_discharges(self):
        self.assertEqual(
            census(
                "def FooResidual («x:y» : Nat) : Prop := «x:y» = «x:y»\n"
                "theorem foo (n : Nat) : FooResidual («x:y» := n) := rfl\n"
            ),
            [("FooResidual", "discharged", [("foo", "uniform")])],
        )

    def test_named_argument_quoted_name_instance_stays_instance(self):
        self.assertEqual(
            census(
                "def FooResidual («x:y» : Nat) : Prop := «x:y» = «x:y»\n"
                "theorem foo : FooResidual («x:y» := 5) := rfl\n"
            ),
            [("FooResidual", "instance_only", [("foo", "instance")])],
        )

    def test_named_argument_reading(self):
        self.assertEqual(
            rc.residual_arguments("FooResidual («x:y» := 5)"),
            [("«x:y»", "5")],
        )
        self.assertEqual(
            rc.residual_arguments("FooResidual («a b» := n)"),
            [("«a b»", "n")],
        )
        self.assertEqual(
            rc.residual_arguments("FooResidual (x := 5)"),
            [("x", "5")],
        )

    def test_bare_identifier_quoted(self):
        self.assertEqual(rc.bare_identifier("«a b»"), "«a b»")
        self.assertEqual(rc.bare_identifier("«x:y»"), "«x:y»")
        self.assertEqual(rc.bare_identifier("Foo.bar"), "Foo.bar")
        self.assertIsNone(rc.bare_identifier("a + b"))

    def test_plain_forall_forms_unchanged(self):
        self.assertEqual(
            rc.forall_binders("a b : Nat"),
            (
                [
                    {"opener": "(", "name": "a", "type": "Nat"},
                    {"opener": "(", "name": "b", "type": "Nat"},
                ],
                [],
            ),
        )
        self.assertEqual(
            rc.forall_binders("x ∈ s"),
            ([{"opener": "(", "name": "x", "type": ""}], ["x ∈ s"]),
        )
        self.assertEqual(
            census(
                "def FooResidual (n : Nat) : Prop := n = n\n"
                "theorem foo : ∀ a : Nat, FooResidual a := fun a => rfl\n"
            ),
            [("FooResidual", "discharged", [("foo", "uniform")])],
        )


if __name__ == "__main__":
    unittest.main()
