"""A spaced block comment in an import list must not hide later modules.

`banned_import_check` cleaned comment markers token by token: a token
that was exactly `/-` (a block comment written with spaces, as in
`import Foo /- c -/ Mathlib.Tactic`) had no closing `-/` inside the same
token, so cleaning stopped there and every module after the comment was
dropped unchecked. The glued spelling `Mathlib.Tactic/-c-/` and a comment
whose text names a banned module were already handled; a banned module
after a spaced (or nested) comment must be flagged, and one inside the
comment must not be.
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


class BannedSpacedCommentTests(unittest.TestCase):
    def test_banned_module_after_spaced_block_comment_is_rejected(self):
        self.assertEqual(
            banned("import Foo /- c -/ Mathlib.Tactic\n"),
            [(lint_style.ERR_TAC, 1)])
        self.assertEqual(
            banned("import /- c -/ Lake.Foo\n"),
            [(lint_style.ERR_TAC2, 1)])
        self.assertEqual(
            banned("import Foo /- outer /- inner -/ still -/ Mathlib.Tactic\n"),
            [(lint_style.ERR_TAC, 1)])

    def test_banned_module_inside_spaced_block_comment_is_not_an_import(self):
        self.assertEqual(banned("import Foo /- Mathlib.Tactic -/ Bar\n"), [])
        self.assertEqual(banned("import Foo /- Lake.Foo -/\n"), [])


if __name__ == "__main__":
    unittest.main()
