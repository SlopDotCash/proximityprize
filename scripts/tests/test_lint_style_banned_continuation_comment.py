"""A comment on an import continuation line must not hide a banned module.

The header line was judged on comment-cleaned modules, but a continuation
line was judged on its raw whitespace tokens: `Mathlib.Tactic -- note`
contains the non-module tokens `--` and `note`, so `banned_import_check`
broke out of the import list and never reported the banned module. The
same held for a leading block comment. A banned module inside the comment
must still not be flagged, and a comment before a real command must still
end the import list.
"""
import importlib.util
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]

with patch.object(sys, "argv", ["lint-style.py"]):
    spec = importlib.util.spec_from_file_location("lint_style", SCRIPTS / "lint-style.py")
    lint_style = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lint_style)


def banned(source):
    lines = list(enumerate(source.splitlines(True), 1))
    errors, _ = lint_style.banned_import_check(lines, Path("Example.lean"))
    return [(code, line_nr) for code, line_nr, _ in errors]


class BannedContinuationCommentTests(unittest.TestCase):
    def test_trailing_line_comment_does_not_hide_banned_module(self):
        self.assertEqual(
            banned("import Foo\n  Mathlib.Tactic -- note\n"),
            [(lint_style.ERR_TAC, 2)])
        self.assertEqual(
            banned("import Foo\n  Lake.Foo -- note\n"),
            [(lint_style.ERR_TAC2, 2)])

    def test_block_comment_does_not_hide_banned_module(self):
        self.assertEqual(
            banned("import Foo\n  Mathlib.Tactic /- note -/\n"),
            [(lint_style.ERR_TAC, 2)])
        self.assertEqual(
            banned("import Foo\n  /- note -/ Mathlib.Tactic\n"),
            [(lint_style.ERR_TAC, 2)])

    def test_banned_module_inside_continuation_comment_is_not_an_import(self):
        self.assertEqual(
            banned("import Foo\n  Bar -- Mathlib.Tactic\n"), [])
        self.assertEqual(
            banned("import Foo\n  Bar /- Lake.Foo -/\n"), [])

    def test_comment_before_a_command_still_ends_the_import_list(self):
        self.assertEqual(
            banned("import Foo\n/- c -/ namespace Bar\nMathlib.Tactic\n"),
            [])


if __name__ == "__main__":
    unittest.main()
