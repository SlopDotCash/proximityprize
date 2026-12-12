"""Comments before the module docstring are not missing-docstring code.

`regular_check` judged the header by raw whitespace tokens, accepting
only the exact tokens `--` and `/-!`. A glued line comment
(`--note`), a plain block comment, or a glued module docstring
(`/-!Doc -/`, valid Lean) between the imports and the docstring read
as code, so ERR_MOD ("module docstring missing, or too late") fired
before the check reached the docstring that was there. The header is
now judged on live code from the shared lexer, and the docstring
opener is located by comment depth, so a `/-!` inside a block comment
or a string still does not count as one.
"""
import importlib.util
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]

with patch.object(sys, "argv", ["lint-style.py"]):
    spec = importlib.util.spec_from_file_location(
        "lint_style", SCRIPTS / "lint-style.py")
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


def regular_errors(lines):
    errors, _ = lint_style.regular_check(list(enumerate(lines, 1)), PATH)
    return [(code, line_nr) for code, line_nr, _ in errors]


class GluedModuleDocstringTests(unittest.TestCase):
    def test_glued_docstring_after_imports_passes(self):
        self.assertEqual(
            regular_errors(HEADER + [
                "import Foo.Bar\n",
                "\n",
                "/-!Doc -/\n",
            ]),
            [])

    def test_comment_separates_import_modifiers_from_keywords(self):
        for separator in (" ", "\n"):
            with self.subTest(separator=separator):
                source = "public/- note -/import Foo.Bar" + separator + "/-!Doc -/\n"
                self.assertEqual(regular_errors(HEADER + source.splitlines(True)), [])

    def test_comments_between_imports_and_docstring_pass(self):
        self.assertEqual(
            regular_errors(HEADER + [
                "import Foo.Bar\n",
                "--note\n",
                "/- note -/\n",
                "/-\n",
                "still a comment\n",
                "-/\n",
                "/-! # Doc\n",
                "-/\n",
            ]),
            [])

    def test_multiline_comment_opened_on_import_line_passes(self):
        self.assertEqual(
            regular_errors(HEADER + [
                "import Foo.Bar /- note\n",
                "still a comment -/\n",
                "/-!Doc -/\n",
            ]),
            [])

    def test_code_after_block_comment_still_fails(self):
        self.assertEqual(
            regular_errors(HEADER + [
                "import Foo.Bar\n",
                "/- note -/ def t : Nat := 0\n",
            ]),
            [(lint_style.ERR_MOD, 7)])

    def test_docstring_opener_inside_block_comment_does_not_count(self):
        self.assertEqual(
            regular_errors(HEADER + [
                "import Foo.Bar\n",
                "/-\n",
                "/-! not a docstring\n",
                "-/\n",
                "-/\n",
                "def t : Nat := 0\n",
            ]),
            [(lint_style.ERR_MOD, 11)])

    def test_docstring_opener_inside_string_does_not_count(self):
        self.assertEqual(
            regular_errors(HEADER + [
                "import Foo.Bar\n",
                'def s : String := "/-!"\n',
            ]),
            [(lint_style.ERR_MOD, 7)])

    def test_missing_docstring_still_fails(self):
        self.assertEqual(
            regular_errors(HEADER + [
                "import Foo.Bar\n",
                "def t : Nat := 0\n",
            ]),
            [(lint_style.ERR_MOD, 7)])


if __name__ == "__main__":
    unittest.main()
