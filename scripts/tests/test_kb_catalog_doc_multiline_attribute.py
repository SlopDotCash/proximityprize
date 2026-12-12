"""A docstring survives a multi-line attribute before its declaration.

Only the ``@[`` opening line kept the pending doc; the continuation
line (``foo]``) read as intervening content and dropped it, so the
declaration was catalogued with no docstring.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations


class DocMultilineAttributeTests(unittest.TestCase):
    def parse(self, source):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "A.lean"
            path.write_text(source, encoding="utf-8")
            return extract_declarations.parse_file(path)

    def test_doc_survives_multiline_attribute(self):
        decls = self.parse(
            "/-- The answer. -/\n"
            "@[simp,\n"
            "  foo]\n"
            "def baz : Nat := 2\n")
        self.assertEqual([(d["name"], d["doc"]) for d in decls],
                         [("baz", "The answer.")])

    def test_closing_line_can_also_declare_the_name(self):
        decls = self.parse(
            "/-- The answer. -/\n"
            "@[simp, -- ] is in a comment\n"
            '  deprecated "use ]" (since := "2026-01-01")] def baz : Nat := 2\n')
        self.assertEqual([(d["name"], d["doc"]) for d in decls],
                         [("baz", "The answer.")])

    def test_brackets_in_quoted_attributes_do_not_leak_a_doc(self):
        decls = self.parse(
            "/-- Not for baz. -/\n"
            "@[«tag[»]\n"
            "#check Nat\n"
            "def baz : Nat := 2\n")
        self.assertEqual([(d["name"], d["doc"]) for d in decls], [("baz", "")])

    def test_intervening_code_still_drops_doc(self):
        decls = self.parse(
            "/-- The answer. -/\n"
            "def other : Nat := 1\n"
            "def baz : Nat := 2\n")
        self.assertEqual([d["doc"] for d in decls], ["The answer.", ""])


if __name__ == "__main__":
    unittest.main()
