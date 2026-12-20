"""Commands are sequential: a second command may share the line.

Lean parses commands one after another, so `theorem a ... theorem
b ...` declares both, and a `variable` or `namespace` may likewise
be followed by a declaration on the same line (or on a continuation
line of the first command's body).  The census read only the first
header of each line and required scope commands to fill their line:
the second declaration was invisible (a provider never discharged
its residual, a residual definition never entered the census), and
a `variable` after a declaration never entered scope, so a later
provider read as uniform and discharged its residual on a
hypothesis it did not have.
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
            r["fq_name"],
            r["status"],
            [(p["name"], p["verdict"]) for p in r["providers"]],
        )
        for r in residuals
    ]


class SequentialCommandsTest(unittest.TestCase):
    def test_provider_after_declaration_on_same_line(self):
        self.assertEqual(
            census(
                "def FooResidual : Prop := True theorem foo : FooResidual := trivial\n"
            ),
            [("FooResidual", "discharged", [("foo", "uniform")])],
        )

    def test_residual_definition_after_declaration_on_same_line(self):
        self.assertEqual(
            census(
                "theorem x : True := trivial def BarResidual : Prop := True\n"
            ),
            [("BarResidual", "open", [])],
        )

    def test_variable_after_declaration_enters_scope(self):
        # On the old reading the `variable` never entered scope, so
        # `foo` read as uniform and discharged the residual on the
        # `False` hypothesis it does not have.
        self.assertEqual(
            census(
                "def FooResidual : Prop := True\n"
                "def y : Nat := 5 variable (h : False)\n"
                "def foo : FooResidual := False.elim h\n"
            ),
            [("FooResidual", "open", [("foo", "conditional")])],
        )

    def test_declaration_after_variable_on_same_line(self):
        self.assertEqual(
            census(
                "def FooResidual : Prop := True\n"
                "variable (h : False) def foo : FooResidual := False.elim h\n"
            ),
            [("FooResidual", "open", [("foo", "conditional")])],
        )

    def test_declaration_after_namespace_on_same_line(self):
        self.assertEqual(
            census(
                "namespace Ns def FooResidual : Prop := True\n"
                "theorem foo : Ns.FooResidual := trivial\n"
                "end Ns\n"
            ),
            [("Ns.FooResidual", "discharged", [("Ns.foo", "uniform")])],
        )

    def test_declaration_after_end_on_same_line(self):
        self.assertEqual(
            census(
                "namespace Ns\n"
                "def FooResidual : Prop := True\n"
                "end Ns theorem foo : Ns.FooResidual := trivial\n"
            ),
            [("Ns.FooResidual", "discharged", [("foo", "uniform")])],
        )

    def test_declaration_after_end_without_name(self):
        # `end theorem foo ...` closes the frame; the keyword is not
        # the frame's name.
        self.assertEqual(
            census(
                "namespace Ns\n"
                "def FooResidual : Prop := True\n"
                "end theorem foo : Ns.FooResidual := trivial\n"
            ),
            [("Ns.FooResidual", "discharged", [("foo", "uniform")])],
        )

    def test_declaration_on_continuation_line(self):
        self.assertEqual(
            census(
                "def FooResidual : Prop := True\n"
                "theorem foo : FooResidual :=\n"
                "  trivial theorem bar : FooResidual := trivial\n"
            ),
            [("FooResidual", "discharged", [("foo", "uniform"), ("bar", "uniform")])],
        )

    def test_attributed_and_private_second_declarations(self):
        self.assertEqual(
            census(
                "def FooResidual : Prop := True @[simp] theorem foo : FooResidual := trivial\n"
            ),
            [("FooResidual", "discharged", [("foo", "uniform")])],
        )
        self.assertEqual(
            census(
                "def FooResidual : Prop := True private theorem foo : FooResidual := trivial\n"
            ),
            [("FooResidual", "discharged", [("foo", "uniform")])],
        )

    def test_three_declarations_on_one_line(self):
        self.assertEqual(
            census(
                "def FooResidual : Prop := True theorem a : FooResidual := trivial"
                " theorem b : FooResidual := trivial\n"
            ),
            [("FooResidual", "discharged", [("a", "uniform"), ("b", "uniform")])],
        )

    def test_mutual_declarations_on_one_line(self):
        self.assertEqual(
            census(
                "mutual def FooResidual : Prop := True def foo : FooResidual := trivial end\n"
            ),
            [("FooResidual", "discharged", [("foo", "uniform")])],
        )

    def test_ordinary_forms_unchanged(self):
        self.assertEqual(
            census(
                "def FooResidual : Prop := True\n"
                "theorem foo : FooResidual := by\n"
                "  match 5 with\n"
                "  | _ => trivial\n"
            ),
            [("FooResidual", "discharged", [("foo", "uniform")])],
        )
        self.assertEqual(
            census(
                "structure S where\n"
                "  x : Nat\n"
                "def FooResidual : Prop := True\n"
                "theorem «theorem» : FooResidual := trivial\n"
            ),
            [("FooResidual", "discharged", [("theorem", "uniform")])],
        )
        self.assertEqual(
            census(
                "macro \"x\" : term => `(theorem)\n"
                "def s : String := \"theorem foo\"\n"
                "def FooResidual : Prop := True\n"
                "theorem foo : FooResidual := trivial\n"
            ),
            [("FooResidual", "discharged", [("foo", "uniform")])],
        )


if __name__ == "__main__":
    unittest.main()
