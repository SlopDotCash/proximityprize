#!/usr/bin/env python3
"""A wrapped declaration name after a block comment is still found.

Blank and `--` comment lines between the kind and its wrapped name
were skipped, but a block-comment line (`theorem` / `/- note -/` /
`foo`) made the declaration catalogue as anonymous, as did a name
sharing its line with a leading block comment.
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


class WrappedNameBlockCommentTests(unittest.TestCase):
    def test_block_comment_line_between_kind_and_name(self):
        self.assertEqual(
            names("theorem\n/- note -/\nfoo : True := trivial\n"), ["foo"])
        self.assertEqual(
            names("theorem\n/- note\n   more -/\nfoo : True := trivial\n"),
            ["foo"])

    def test_name_after_leading_block_comment(self):
        self.assertEqual(
            names("theorem\n/- note -/ foo : True := trivial\n"), ["foo"])

    def test_name_after_multiline_nested_comment(self):
        self.assertEqual(
            names("theorem\n/- line\n/- nested -/ end -/ foo : True := trivial\n"),
            ["foo"],
        )

    def test_anonymous_instance_unchanged(self):
        self.assertEqual(
            names("instance : Inhabited Nat := ⟨0⟩\n"),
            ["_anon_instance_1"])


if __name__ == "__main__":
    unittest.main()
