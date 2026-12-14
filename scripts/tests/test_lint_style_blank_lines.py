"""Whitespace-only lines must not crash the Lean style linter.

`line_endings_check` only normalises a line ending in `" \\n"`, so a line
that is only whitespace ending in a tab (`"\\t\\n"`) survives into the later
checks, and `annotate_comments` only treats an exactly empty line (`"\\n"`)
as blank. `import_only_check`, `banned_import_check` and `regular_check`
all index `line.split()[0]` without guarding the empty split, so such a
line crashes the linter with `IndexError` instead of being skipped like any
other blank line. A linter should report style, not die on valid whitespace.
"""
import importlib.util
import io
import sys
from contextlib import redirect_stdout
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]

# lint-style.py runs its CLI loop at import time, so load it with an empty argv.
with patch.object(sys, "argv", ["lint-style.py"]):
    spec = importlib.util.spec_from_file_location("lint_style", SCRIPTS / "lint-style.py")
    lint_style = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lint_style)

HEADER = (
    "/-\n"
    "Copyright (c) 2026 nubs\n"
    "SPDX-License-Identifier: MIT OR Apache-2.0\n"
    "Authors: Test\n"
    "-/\n"
    "\n"
    "/-! Module docstring -/\n"
    "\n"
)

PATH = Path("Probe.lean")


def enum_lines(lines: list[str]):
    return list(enumerate(lines, 1))


class ImportOnlyCheckTests(unittest.TestCase):
    def test_tab_only_line_between_imports_is_skipped(self):
        lines = enum_lines(["import A\n", "\t\n", "import B\n"])
        self.assertTrue(lint_style.import_only_check(lines, PATH))

    def test_mixed_whitespace_only_line_is_skipped(self):
        lines = enum_lines(["import A\n", "  \t \n", "import B\n"])
        self.assertTrue(lint_style.import_only_check(lines, PATH))


class BannedImportCheckTests(unittest.TestCase):
    def test_tab_only_line_between_imports_is_skipped(self):
        lines = enum_lines(["import A\n", "\t\n", "import B\n"])
        errors, _ = lint_style.banned_import_check(lines, PATH)
        self.assertEqual(errors, [])


class RegularCheckTests(unittest.TestCase):
    def test_tab_only_line_between_imports_is_skipped(self):
        # No `/-!` docstring, so the import block itself is scanned.
        lines = enum_lines([
            "/-\n",
            "Copyright (c) 2026 nubs\n",
            "SPDX-License-Identifier: MIT OR Apache-2.0\n",
            "Authors: Test\n",
            "-/\n",
            "\n",
            "import A\n",
            "\t\n",
            "import B\n",
        ])
        errors, _ = lint_style.regular_check(lines, PATH)
        self.assertEqual(errors, [])

    def test_tab_only_line_before_copy_block_is_skipped(self):
        lines = enum_lines(["\t\n", "/-\n", "Copyright (c) 2026 nubs\n"])
        errors, _ = lint_style.regular_check(lines, PATH)
        self.assertEqual(
            errors, [(lint_style.ERR_COP, 1, PATH)])


class LintEndToEndTests(unittest.TestCase):
    def test_file_with_tab_only_line_between_imports_lints_without_crashing(self):
        source = HEADER + "import A\n\t\nimport B\n"
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "Probe.lean"
            path.write_text(source, encoding="utf-8")
            lint_style.new_exceptions = False
            buffer = io.StringIO()
            with redirect_stdout(buffer):
                lint_style.lint(path)
            output = buffer.getvalue().splitlines()
            self.assertEqual(len(output), 1)
            self.assertIn("line=10,code=ERR_TWS", output[0])


if __name__ == "__main__":
    unittest.main()
