#!/usr/bin/env python3
"""A block comment between declaration header tokens is trivia.

Lean treats comments as whitespace between tokens, so
``def /- note -/ foo`` declares ``foo``. The declaration pattern was
matched against the raw line, so the name group failed and the
declaration catalogued as anonymous; with the comment between a
modifier and the kind (``private /-x-/ def foo``) the whole match
failed and the declaration was missing from the catalog.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import extract_declarations


def names(text):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "F.lean"
        path.write_text(text, encoding="utf-8")
        return [d["name"] for d in extract_declarations.parse_file(path)]


class DeclInlineCommentTests(unittest.TestCase):
    def test_comment_between_kind_and_name(self):
        self.assertEqual(names("def /- note -/ foo := 1\n"), ["foo"])
        self.assertEqual(
            names("def /- a /- b -/ c -/ foo := 1\n"), ["foo"])

    def test_comment_between_modifier_and_kind(self):
        self.assertEqual(
            names("private /- note -/ def foo := 1\n"), ["foo"])
        self.assertEqual(
            names("noncomputable /-x-/ def foo := 1\n"), ["foo"])

    def test_comment_after_attribute(self):
        self.assertEqual(
            names("@[simp] /- note -/ theorem foo : True := trivial\n"),
            ["foo"])

    def test_glued_comment_between_kind_and_name(self):
        self.assertEqual(names("def/-x-/foo := 1\n"), ["foo"])

    def test_comment_text_in_strings_and_quoted_names_kept(self):
        self.assertEqual(
            names('def foo : String := "/- x -/"\n'), ["foo"])
        self.assertEqual(names("def «a--b» := 1\n"), ["«a--b»"])

    def test_anonymous_instance_unchanged(self):
        self.assertEqual(
            names("instance : Inhabited Nat := ⟨0⟩\n"),
            ["_anon_instance_1"])


if __name__ == "__main__":
    unittest.main()
