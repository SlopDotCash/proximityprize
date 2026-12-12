"""Every module in a one-line import list is subject to the banned-import check.

Lean import lists name several modules on one line
(`import Mathlib.Data.Nat.Basic Mathlib.Tactic`). The legacy style linter
only inspected the first module token, so a banned module in any later
position passed the classic-downstream style baseline unchecked.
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


class BannedImportListTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.linter = load_linter()

    def banned(self, source):
        lines = list(enumerate(source.splitlines(True), 1))
        errors, _ = self.linter.banned_import_check(lines, Path("Example.lean"))
        return [(code, line_nr) for code, line_nr, _ in errors]

    def test_banned_module_after_the_first_is_rejected(self):
        self.assertEqual(
            self.banned("import Mathlib.Data.Nat.Basic Mathlib.Tactic\n"),
            [(self.linter.ERR_TAC, 1)],
        )
        self.assertEqual(
            self.banned("import Mathlib.Data.Nat.Basic Lake.Foo\n"),
            [(self.linter.ERR_TAC2, 1)],
        )
        self.assertEqual(
            self.banned("import Foo Bar Lake\n"),
            [(self.linter.ERR_TAC2, 1)],
        )

    def test_first_module_and_clean_lists_are_unchanged(self):
        self.assertEqual(
            self.banned("import Mathlib.Tactic Mathlib.Data.Nat.Basic\n"),
            [(self.linter.ERR_TAC, 1)],
        )
        self.assertEqual(
            self.banned("import Mathlib.Data.Nat.Basic Mathlib.Tactic.Common\n"), [])
        self.assertEqual(self.banned("import Foo Bar\n"), [])

    def test_both_banned_kinds_on_one_line_are_reported_once_each(self):
        self.assertEqual(
            self.banned("import Lake.Foo Mathlib.Tactic Lake.Bar Mathlib.Tactic\n"),
            [(self.linter.ERR_TAC2, 1), (self.linter.ERR_TAC, 1)],
        )

    def test_import_modifiers_do_not_hide_a_banned_module(self):
        for source in (
            "public import Mathlib.Tactic\n",
            "meta import Lake.Foo\n",
            "import all Mathlib.Tactic\n",
            "public import all Foo Mathlib.Tactic\n",
            "module\npublic import Foo Mathlib.Tactic\n",
            "public meta import Mathlib.Tactic\n",
            "public meta import Lake.Foo\n",
            "meta public import Foo Mathlib.Tactic\n",
        ):
            with self.subTest(source=source):
                self.assertEqual(len(self.banned(source)), 1)

    def test_quoted_components_are_compared_canonically(self):
        self.assertEqual(
            self.banned("import Foo «Mathlib».Tactic\n"),
            [(self.linter.ERR_TAC, 1)],
        )
        # One quoted component containing a dot is a different module name,
        # not the Mathlib.Tactic namespace.
        self.assertEqual(self.banned("import «Mathlib.Tactic»\n"), [])

    def test_comment_adjacent_to_module_name(self):
        # A comment glued to the module name is valid Lean and must not
        # hide the banned module from the exact-component comparison.
        self.assertEqual(
            self.banned("import Mathlib.Tactic--note\n"),
            [(self.linter.ERR_TAC, 1)],
        )
        self.assertEqual(
            self.banned("import Mathlib.Tactic/-c-/\n"),
            [(self.linter.ERR_TAC, 1)],
        )
        self.assertEqual(
            self.banned("import Lake/-c-/\n"),
            [(self.linter.ERR_TAC2, 1)],
        )
        # Everything after an adjacent -- is comment, not imports.
        self.assertEqual(self.banned("import Foo--note Mathlib.Tactic\n"), [])
        # Comment markers inside a quoted component are part of the name.
        self.assertEqual(self.banned("import «Foo--bar»\n"), [])

    def test_banned_module_on_import_continuation_line_is_rejected(self):
        cases = (
            ("import\n  Mathlib.Tactic\n", [(self.linter.ERR_TAC, 2)]),
            ("import Mathlib.Data.Nat.Basic\n  Lake.Foo\n",
             [(self.linter.ERR_TAC2, 2)]),
            ("public import all\n  Mathlib.Tactic\n",
             [(self.linter.ERR_TAC, 2)]),
            ("import\n  all Mathlib.Tactic\n", [(self.linter.ERR_TAC, 2)]),
            ("import\n\n  -- note\n  Mathlib.Tactic\n",
             [(self.linter.ERR_TAC, 4)]),
            ("import Foo\nopen Mathlib.Tactic\n", []),
            ("import Foo\ntheorem bar : True := trivial\n", []),
        )
        for source, expected in cases:
            with self.subTest(source=source):
                self.assertEqual(self.banned(source), expected)

    def test_banned_names_in_a_trailing_comment_are_not_imports(self):
        self.assertEqual(
            self.banned("import Foo -- Mathlib.Tactic and Lake.Foo\n"), [])
        self.assertEqual(
            self.banned("import Foo /- Mathlib.Tactic -/\n"), [])


if __name__ == "__main__":
    unittest.main()
