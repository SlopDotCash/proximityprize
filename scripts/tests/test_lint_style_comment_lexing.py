"""Comment tracking in lint-style must lex, not count comment markers.

`annotate_comments` counted `/-` / `-/` substrings per line, so a `"/-"`
string opened a phantom block comment and every following line was
classified as comment text: a forbidden `set_option` after such a line
escaped ERR_OPT. Conversely `/--/` is a doc comment whose body starts
after `/--`, so it does not close itself; counting its overlapping
`-/` ended the comment early and flagged `set_option` text that is
still inside the doc comment.
"""
import importlib.util
import sys
from pathlib import Path
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]

with patch.object(sys, "argv", ["lint-style.py"]):
    spec = importlib.util.spec_from_file_location("lint_style", SCRIPTS / "lint-style.py")
    lint_style = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lint_style)

PATH = Path("Probe.lean")


def set_option_errors(lines):
    errors, _ = lint_style.set_option_check(list(enumerate(lines, 1)), PATH)
    return errors


class CommentLexingTests(unittest.TestCase):
    def test_comment_opener_in_string_does_not_hide_set_option(self):
        errors = set_option_errors([
            'def s : String := "/-"\n',
            "set_option pp.all true in\n",
            "def t : Nat := 0\n",
        ])
        self.assertEqual(errors, [(lint_style.ERR_OPT, 2, PATH)])

    def test_comment_opener_in_char_literal_does_not_hide_set_option(self):
        errors = set_option_errors([
            "def c : Char := '/'\n",
            "def d : String := \"-/\"\n",
            "set_option profiler true in\n",
            "def t : Nat := 0\n",
        ])
        self.assertEqual(errors, [(lint_style.ERR_OPT, 3, PATH)])

    def test_doc_comment_slash_does_not_close_itself(self):
        errors = set_option_errors([
            "/--/\n",
            "set_option pp.all true\n",
            "-/\n",
            "def t : Nat := 0\n",
        ])
        self.assertEqual(errors, [])

    def test_real_block_comment_still_hides_set_option(self):
        errors = set_option_errors([
            "/- nested /- inner -/ still comment\n",
            "set_option pp.all true\n",
            "-/\n",
            "set_option trace.Meta true in\n",
            "def t : Nat := 0\n",
        ])
        self.assertEqual(errors, [(lint_style.ERR_OPT, 4, PATH)])


if __name__ == "__main__":
    unittest.main()
