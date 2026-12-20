"""A declaration scoped by `in` may share the scoped command's line.

Lean's `in` is a trailing command parser (`" in" >> ppLine >>
commandParser` in `Lean/Parser/Command.lean`), and `ppLine` accepts a
plain space, so `variable (n : Nat) in theorem foo ...` is one
command sequence on one line; `expandInCmd` scopes the `variable` to
that single declaration.  The census read only a trailing `in`, so the
declaration was invisible: a provider after `in` never discharged its
residual, a residual definition after `in` never entered the census,
and the one-shot variable leaked into the section frame for every
later declaration.  Untracked scoped commands (`open`, `set_option`)
hid their declarations the same way.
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


def parsed(source: str):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "ArkLib").mkdir()
        path = root / "ArkLib" / "Probe.lean"
        path.write_text(source, encoding="utf-8")
        return rc.parse_file(path, root)


class SameLineInTest(unittest.TestCase):
    def test_variable_in_provider_discharges(self):
        self.assertEqual(
            census(
                "def FooResidual (n : Nat) : Prop := n = n\n"
                "variable (n : Nat) in theorem foo : FooResidual n := rfl\n"
            ),
            [("FooResidual", "discharged", [("foo", "uniform")])],
        )

    def test_variable_in_residual_definition_is_counted(self):
        self.assertEqual(
            census(
                "variable (α : Type) in def BarResidual : Prop := ∀ x : α, x = x\n"
            ),
            [("BarResidual", "open", [])],
        )

    def test_include_in_provider_is_conditional(self):
        self.assertEqual(
            census(
                "def FooResidual (n : Nat) : Prop := n = n\n"
                "variable (h : False)\n"
                "include h in theorem foo : FooResidual 5 := h.elim\n"
            ),
            [("FooResidual", "open", [("foo", "conditional")])],
        )

    def test_set_option_in_provider_discharges(self):
        self.assertEqual(
            census(
                "def FooResidual (n : Nat) : Prop := n = n\n"
                "set_option maxHeartbeats 400000 in theorem foo (n : Nat) : FooResidual n := rfl\n"
            ),
            [("FooResidual", "discharged", [("foo", "uniform")])],
        )

    def test_one_shot_variable_does_not_leak(self):
        decls = parsed(
            "variable (h : False) in theorem foo : True := trivial\n"
            "theorem bar : True := trivial\n"
        )
        self.assertEqual(
            [(d["name"], [e["name"] for e in d["section_vars"]]) for d in decls],
            [("foo", ["h"]), ("bar", [])],
        )

    def test_chained_and_attributed_declarations_are_seen(self):
        decls = parsed(
            "variable (a : Nat) in variable (b : Nat) in theorem foo : True := trivial\n"
            "variable (n : Nat) in @[simp] theorem bar : True := trivial\n"
            "open Nat in theorem baz : True := trivial\n"
        )
        self.assertEqual(
            [(d["kind"], d["name"]) for d in decls],
            [("theorem", "foo"), ("theorem", "bar"), ("theorem", "baz")],
        )

    def test_column0_binder_interior_before_in(self):
        # The binder interior finishes in column 0; the command (and
        # its `in`) continues on that line.
        self.assertEqual(
            census(
                "def FooResidual (n : Nat) : Prop := n = n\n"
                "variable (h :\n"
                "False)\n"
                "include h in theorem foo : FooResidual 5 := h.elim\n"
            ),
            [("FooResidual", "open", [("foo", "conditional")])],
        )

    def test_trailing_in_next_line_still_scopes(self):
        self.assertEqual(
            census(
                "def FooResidual (n : Nat) : Prop := n = n\n"
                "variable (n : Nat) in\n"
                "theorem foo : FooResidual n := rfl\n"
            ),
            [("FooResidual", "discharged", [("foo", "uniform")])],
        )

    def test_plain_variable_and_declaration_unchanged(self):
        self.assertEqual(
            census(
                "def FooResidual (n : Nat) : Prop := n = n\n"
                "variable (n : Nat)\n"
                "theorem foo : FooResidual n := rfl\n"
            ),
            [("FooResidual", "discharged", [("foo", "uniform")])],
        )

    def test_quoted_in_name_is_not_the_combinator(self):
        decls = parsed(
            "variable («in» : Nat)\n"
            "include «in» in theorem foo : True := trivial\n"
        )
        self.assertEqual(
            [(d["name"], d["includes"]) for d in decls],
            [("foo", ["«in»"])],
        )


if __name__ == "__main__":
    unittest.main()
