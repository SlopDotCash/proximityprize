"""A declaration head joined to its keyword is still a declaration.

Lean accepts a quoted name joined to its declaration keyword
(`theorem«foo»`, `structure«S»`): « is a token boundary, the same
spelling `lean_lexer._IMPORT_LINE` allows after `import`
(`import«Foo»`). The residual census head regexes required whitespace
between the keyword and the name, so a joined head recorded no
declaration at all: its residuals were attributed to the previous
declaration (or dropped), and a joined type declaration never marked
its name as a proposition. An instance head may also join its
priority, a binder, or the anonymous colon (`instance(priority :=
low) foo`, `instance(x : Nat) : ...`, `instance: ...`), all of
which were likewise invisible.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import residual_census


class JoinedDeclHeadsTest(unittest.TestCase):
    def test_joined_theorem_matches(self):
        m = residual_census.DECL_RE.match("theorem«foo» : True := sorry")
        self.assertIsNotNone(m)
        self.assertEqual(m.groups(), ("theorem", "«foo»"))

    def test_joined_def_and_dotted_name_match(self):
        self.assertEqual(
            residual_census.DECL_RE.match("def«f» : Nat := 1").groups(),
            ("def", "«f»"))
        self.assertEqual(
            residual_census.DECL_RE.match(
                "theorem«A».b : True := sorry").groups(),
            ("theorem", "«A».b"))

    def test_joined_under_modifier_matches(self):
        m = residual_census.DECL_RE.match(
            "private lemma«aux» : True := sorry")
        self.assertEqual(m.groups(), ("lemma", "«aux»"))

    def test_joined_type_declarations_match(self):
        self.assertEqual(
            residual_census.TYPE_DECL_RE.match(
                "structure«S» : Prop where").groups(),
            ("structure", "«S»"))
        self.assertEqual(
            residual_census.TYPE_DECL_RE.match(
                "class inductive«CI» where").groups(),
            ("class inductive", "«CI»"))

    def test_joined_instance_name_matches(self):
        m = residual_census.INSTANCE_RE.match(
            "instance«inst» : Inhabited Nat := ⟨0⟩")
        self.assertIsNotNone(m)
        self.assertEqual(m.group(1), "«inst»")

    def test_joined_instance_priority_matches(self):
        m = residual_census.INSTANCE_RE.match(
            "instance(priority := low) foo : Inhabited Nat := ⟨0⟩")
        self.assertIsNotNone(m)
        self.assertEqual(m.group(1), "foo")

    def test_joined_instance_anonymous_forms_match(self):
        self.assertIsNotNone(residual_census.INSTANCE_RE.match(
            "instance: Inhabited Nat := ⟨0⟩"))
        self.assertIsNotNone(residual_census.INSTANCE_RE.match(
            "instance(x : Nat) : Inhabited Nat := ⟨x⟩"))

    def test_spaced_controls_unchanged(self):
        self.assertEqual(
            residual_census.DECL_RE.match(
                "theorem plain : True := sorry").groups(),
            ("theorem", "plain"))
        self.assertEqual(
            residual_census.DECL_RE.match(
                "theorem «spaced» : True := sorry").groups(),
            ("theorem", "«spaced»"))
        self.assertEqual(
            residual_census.TYPE_DECL_RE.match(
                "structure S : Prop where").groups(),
            ("structure", "S"))
        self.assertEqual(
            residual_census.INSTANCE_RE.match(
                "instance (priority := low) foo : Inhabited Nat := ⟨0⟩"
            ).group(1),
            "foo")
        self.assertIsNotNone(residual_census.INSTANCE_RE.match(
            "instance : Inhabited Nat := ⟨0⟩"))

    def test_keyword_prefix_identifiers_do_not_match(self):
        self.assertIsNone(residual_census.DECL_RE.match(
            "theoremFoo : True := sorry"))
        self.assertIsNone(residual_census.TYPE_DECL_RE.match(
            "structureFoo : Prop where"))
        self.assertIsNone(residual_census.INSTANCE_RE.match(
            "instanceFoo : Inhabited Nat := ⟨0⟩"))


if __name__ == "__main__":
    unittest.main()
