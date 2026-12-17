"""Module-system headers must not read as a missing module docstring.

Canonical files open with `module` and `public import` / `meta import`
lines before the `/-!` docstring. `banned_import_check` already knows
those spellings, but `regular_check` only accepted a bare `import`, so
the `module` line itself was reported as ERR_MOD ("module docstring
missing, or too late") and the check stopped before the real docstring.
`import_only_check` likewise treated a module-system umbrella of nothing
but imports as a code file, so the too-long-file exemption never applied
to it.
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


def regular_errors(lines):
    errors, _ = lint_style.regular_check(list(enumerate(lines, 1)), PATH)
    return [(code, line_nr) for code, line_nr, _ in errors]


class ModuleHeaderTests(unittest.TestCase):
    def test_module_and_public_import_before_docstring_pass(self):
        self.assertEqual(
            regular_errors(HEADER + [
                "module\n",
                "\n",
                "public import Foo.Bar\n",
                "meta import Foo.Baz\n",
                "\n",
                "/-! # Doc\n",
                "-/\n",
            ]),
            [])

    def test_missing_docstring_after_module_header_still_fails(self):
        self.assertEqual(
            regular_errors(HEADER + [
                "module\n",
                "public import Foo.Bar\n",
                "def t : Nat := 0\n",
            ]),
            [(lint_style.ERR_MOD, 8)])

    def test_module_system_umbrella_is_import_only(self):
        lines = list(enumerate([
            "module\n",
            "public import Foo.Bar\n",
            "meta import Foo.Baz\n",
            "import Foo.Qux\n",
        ], 1))
        self.assertTrue(lint_style.import_only_check(lines, PATH))
        lines.append((5, "def t : Nat := 0\n"))
        self.assertFalse(lint_style.import_only_check(lines, PATH))


if __name__ == "__main__":
    unittest.main()
