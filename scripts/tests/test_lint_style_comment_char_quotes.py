"""Quotes in comments and char literals must not toggle string tracking.

`annotate_strings` counted every unescaped `"` on a line, including one
inside a `--` line comment, a same-line `/- ... -/` block comment, or the
character literal `'"'`. Each flipped the in-string state, so a forbidden
`set_option` on the next line was classified as string text and escaped
the ERR_OPT gate.
"""
import importlib.util
import sys
from pathlib import Path
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]

with patch.object(sys, "argv", ["lint-style.py"]):
    spec = importlib.util.spec_from_file_location(
        "lint_style", SCRIPTS / "lint-style.py")
    lint_style = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lint_style)


def errors_for(lines):
    numbered = [(i + 1, line) for i, line in enumerate(lines)]
    errors, _ = lint_style.set_option_check(numbered, "Fixture.lean")
    return errors


class CommentAndCharQuotes(unittest.TestCase):
    def test_line_comment_quote_does_not_hide_set_option(self):
        self.assertEqual(len(errors_for(
            ['-- a " quote\n', 'set_option pp.all true in\n'])), 1)

    def test_block_comment_quote_does_not_hide_set_option(self):
        self.assertEqual(len(errors_for(
            ['/- a " quote -/\n', 'set_option pp.all true in\n'])), 1)

    def test_char_literal_quote_does_not_hide_set_option(self):
        self.assertEqual(len(errors_for(
            ["def c : Char := '\"'\n", 'set_option pp.all true in\n'])), 1)

    def test_set_option_inside_multiline_string_still_ignored(self):
        self.assertEqual(errors_for(
            ['def s : String := "start\n',
             'set_option pp.all true\n',
             'end"\n']), [])


if __name__ == "__main__":
    unittest.main()
