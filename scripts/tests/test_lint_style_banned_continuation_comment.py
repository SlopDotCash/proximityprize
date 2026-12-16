"""A trailing comment must not end the banned-import scan on a continuation line.

Lean import lists continue on following lines, and a continuation line may
carry a trailing comment. ``banned_import_check`` split the raw line and
required every token to be module-shaped, so a prose token such as
``notes.`` or ``e.g.`` in the comment failed the test, ended the scan,
and hid the banned module on that line and every import after it.
"""
import importlib.util
from pathlib import Path
import sys
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]


def load_linter():
    spec = importlib.util.spec_from_file_location("lint_style", SCRIPTS / "lint-style.py")
    module = importlib.util.module_from_spec(spec)
    argv = sys.argv
    sys.argv = ["lint-style.py"]
    try:
        spec.loader.exec_module(module)
    finally:
        sys.argv = argv
    return module


class BannedContinuationCommentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.linter = load_linter()

    def banned(self, source):
        lines = list(enumerate(source.splitlines(True), 1))
        errors, _ = self.linter.banned_import_check(lines, Path("Example.lean"))
        return [(code, line_nr) for code, line_nr, _ in errors]

    def test_line_comment_with_dotted_prose_does_not_hide_banned_module(self):
        self.assertEqual(
            self.banned("import Foo\n  Mathlib.Tactic -- tactics.\n"),
            [(self.linter.ERR_TAC, 2)],
        )
        self.assertEqual(
            self.banned("import Foo\n  Lake.Foo -- e.g. slow\n"),
            [(self.linter.ERR_TAC2, 2)],
        )

    def test_block_comment_with_dotted_prose_does_not_hide_banned_module(self):
        self.assertEqual(
            self.banned("import Foo\n  Mathlib.Tactic /- tactics. -/\n"),
            [(self.linter.ERR_TAC, 2)],
        )

    def test_scan_continues_past_a_commented_continuation_line(self):
        self.assertEqual(
            self.banned("import Foo\n  Bar -- see notes.\n  Mathlib.Tactic\n"),
            [(self.linter.ERR_TAC, 3)],
        )

    def test_commented_continuation_without_banned_module_stays_clean(self):
        self.assertEqual(
            self.banned("import Foo\n  Bar -- see notes.\n  Baz\n"), [])
        self.assertEqual(
            self.banned("import Foo\n  Bar -- Mathlib.Tactic.\n"), [])

    def test_banned_name_inside_a_multiline_comment_is_not_an_import(self):
        self.assertEqual(
            self.banned("import Foo /-\nMathlib.Tactic\n-/ Bar\n"), [])


if __name__ == "__main__":
    unittest.main()
