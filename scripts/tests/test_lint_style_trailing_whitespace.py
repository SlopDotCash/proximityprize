"""Trailing tabs and trailing whitespace at EOF are style errors too.

`line_endings_check` only flagged a space before a newline, so a
line ending in a tab (or in spaces/tabs on a final line with no
newline) passed ERR_TWS and `--fix` left it in place, although the
whitespace gate (`lintWhitespace.sh`) rejects both spellings.
"""
import importlib.util
from pathlib import Path
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location(
    "lint_style_trailing", SCRIPTS / "lint-style.py")
lint_style = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lint_style)


class TrailingWhitespaceTests(unittest.TestCase):
    def check(self, lines):
        return lint_style.line_endings_check(
            list(enumerate(lines, 1)), Path("Foo.lean"))

    def test_tab_before_newline_is_flagged_and_fixed(self):
        errors, newlines = self.check(["def foo := 1\t\n", "def bar := 2 \t \n"])
        self.assertEqual([line for _, line, _ in errors], [1, 2])
        self.assertEqual([line for _, line in newlines],
                         ["def foo := 1\n", "def bar := 2\n"])

    def test_trailing_whitespace_at_eof_is_flagged_and_fixed(self):
        errors, newlines = self.check(["def foo := 1   ", "def bar := 2\t"])
        self.assertEqual([line for _, line, _ in errors], [1, 2])
        self.assertEqual([line for _, line in newlines],
                         ["def foo := 1", "def bar := 2"])

    def test_clean_and_internal_whitespace_pass(self):
        lines = ["def foo := 1\n", "def bar :=\t2\n", "\n", "def baz := 3"]
        errors, newlines = self.check(lines)
        self.assertEqual(errors, [])
        self.assertEqual([line for _, line in newlines], lines)


if __name__ == "__main__":
    unittest.main()
