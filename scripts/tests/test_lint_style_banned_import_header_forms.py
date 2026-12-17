"""Banned imports must not hide behind other import-header spellings.

Lean accepts a `prelude` line before the imports, the whole header on
one line (`module prelude public import Foo`), and an escaped first
component glued to the keyword (`import«Foo».Bar`,
`import all«Foo».Bar`). The banned-import check only recognised a bare
or `public`/`meta` import token, so `Mathlib.Tactic` in any of those
spellings passed the classic-downstream style baseline unchecked, and
an import-only file using them was not recognised as import-only.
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


class BannedImportHeaderForms(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.linter = load_linter()

    def banned(self, source):
        lines = list(enumerate(source.splitlines(True), 1))
        errors, _ = self.linter.banned_import_check(lines, Path("Example.lean"))
        return [(code, line_nr) for code, line_nr, _ in errors]

    def import_only(self, source):
        lines = list(enumerate(source.splitlines(True), 1))
        return self.linter.import_only_check(lines, Path("Example.lean"))

    def test_prelude_and_one_line_headers_are_checked(self):
        self.assertEqual(
            self.banned("module\nprelude\npublic import Mathlib.Tactic\n"),
            [(self.linter.ERR_TAC, 3)])
        self.assertEqual(
            self.banned("module prelude public import Lake.Foo\n"),
            [(self.linter.ERR_TAC2, 1)])

    def test_glued_escaped_components_are_checked(self):
        self.assertEqual(
            self.banned("import«Mathlib».Tactic\n"),
            [(self.linter.ERR_TAC, 1)])
        self.assertEqual(
            self.banned("import all«Mathlib».Tactic\n"),
            [(self.linter.ERR_TAC, 1)])

    def test_clean_headers_stay_clean_and_import_only(self):
        for source in (
            "module\nprelude\npublic import Foo\n",
            "module prelude public import Foo\n",
            "import«Foo».Bar\n",
            "import all«Foo».Bar\n",
        ):
            with self.subTest(source=source):
                self.assertEqual(self.banned(source), [])
                self.assertTrue(self.import_only(source))


if __name__ == "__main__":
    unittest.main()
