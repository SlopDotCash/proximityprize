"""A trailing comment on the `module` header line is still the header.

The module-system checks recognised the header only as the exact token
list ``["module"]``, so ``module -- umbrella`` (likewise a block comment,
or the glued ``module--umbrella``) read as code: `regular_check`
reported ERR_MOD before the real docstring, `import_only_check` treated
an import-only umbrella as a code file, and -- worst --
`banned_import_check` broke out of its scan on that line, so a following
``import Mathlib.Tactic`` was never checked at all.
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

PATH = Path("Probe.lean")
HEADER = [
    "/-\n",
    "Copyright (c) 2026 nubs\n",
    "Released under Apache 2.0 license.\n",
    "Authors: Test\n",
    "-/\n",
]
MODULE_LINES = [
    "module\n",
    "module -- umbrella\n",
    "module /- umbrella -/\n",
    "module /- nested /- note -/ header -/ -- comment\n",
    "module--umbrella\n",
]


def regular_errors(lines):
    errors, _ = lint_style.regular_check(list(enumerate(lines, 1)), PATH)
    return [(code, line_nr) for code, line_nr, _ in errors]


class ModuleHeaderCommentTests(unittest.TestCase):
    def test_commented_module_header_before_docstring_passes(self):
        for module_line in MODULE_LINES:
            with self.subTest(module_line=module_line):
                self.assertEqual(
                    regular_errors(HEADER + [
                        module_line,
                        "\n",
                        "public import Foo.Bar\n",
                        "\n",
                        "/-! # Doc\n",
                        "-/\n",
                    ]),
                    [])

    def test_commented_module_umbrella_is_import_only(self):
        for module_line in MODULE_LINES:
            with self.subTest(module_line=module_line):
                lines = list(enumerate([
                    module_line,
                    "public import Foo.Bar\n",
                    "import Foo.Qux\n",
                ], 1))
                self.assertTrue(lint_style.import_only_check(lines, PATH))

    def test_banned_import_after_commented_module_header_is_checked(self):
        for module_line in MODULE_LINES:
            with self.subTest(module_line=module_line):
                lines = list(enumerate([
                    module_line,
                    "import Mathlib.Tactic\n",
                ], 1))
                errors, _ = lint_style.banned_import_check(lines, PATH)
                self.assertEqual(
                    [(code, line_nr) for code, line_nr, _ in errors],
                    [(lint_style.ERR_TAC, 2)])

    def test_non_comment_after_module_is_not_a_header(self):
        for module_line in ("module Foo\n", "module /- c -/ def\n", 'module "literal"\n'):
            with self.subTest(module_line=module_line):
                self.assertEqual(
                    regular_errors(HEADER + [module_line]),
                    [(lint_style.ERR_MOD, 6)])
                lines = list(enumerate([module_line], 1))
                self.assertFalse(lint_style.import_only_check(lines, PATH))


if __name__ == "__main__":
    unittest.main()
