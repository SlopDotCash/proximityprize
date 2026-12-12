"""A priority clause may carry whitespace or wrap across lines.

``instance ( priority := 100 ) myInst`` was catalogued as anonymous
because the priority-clause check required the exact ``(priority``
spelling, and a clause wrapped across lines
(``instance (priority :=`` / ``100) myInst``) never found its closing
paren on the opening line.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations


class PriorityWhitespaceTests(unittest.TestCase):
    def names(self, source):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "A.lean"
            path.write_text(source, encoding="utf-8")
            return [d["name"] for d in extract_declarations.parse_file(path)]

    def test_space_after_open_paren(self):
        self.assertEqual(
            self.names("instance ( priority := 100 ) myInst : Foo := sorry\n"),
            ["myInst"])

    def test_tab_after_open_paren(self):
        self.assertEqual(
            self.names("instance (\tpriority := 100) myInst : Foo := sorry\n"),
            ["myInst"])

    def test_clause_wrapped_across_lines(self):
        self.assertEqual(
            self.names(
                "instance (priority :=\n  100) myInst : Foo := sorry\n"),
            ["myInst"])

    def test_clause_opening_wrapped(self):
        self.assertEqual(
            self.names(
                "instance (\n  priority := 100) myInst : Foo := sorry\n"),
            ["myInst"])

    def test_name_wrapped_after_multiline_clause(self):
        self.assertEqual(
            self.names(
                "instance (priority :=\n  100)\n  myInst : Foo := sorry\n"),
            ["myInst"])

    def test_closing_parenthesis_in_line_comment_does_not_end_clause(self):
        self.assertEqual(
            self.names("instance (priority := -- )\n  (100)) myInst : Foo := sorry\n"),
            ["myInst"])

    def test_anonymous_priority_instance_stays_anonymous(self):
        self.assertEqual(
            self.names("instance ( priority := 100 ) : Foo := sorry\n"),
            ["_anon_instance_1"])


if __name__ == "__main__":
    unittest.main()
