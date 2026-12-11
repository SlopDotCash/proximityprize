"""An empty Lean file must not crash the style linter.

`lint()` pipes every file through the same checks, and two of them index
into the line list unconditionally: `four_spaces_in_second_line` starts
with `newlines = [lines[0]]` and `nonterminal_simp_check` ends with
`newlines.append(lines[-1])`. An empty file therefore dies with
`IndexError` instead of linting cleanly, and because
`scripts/lint-style.sh` runs the linter over every non-canonical Lean
file in one invocation, one empty file aborts the whole lint run (no
other file gets linted). An empty file has no style to report, so both
checks return no errors for it.
"""
import importlib.util
import sys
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

PATH = Path("Probe.lean")


class EmptyFileCheckTests(unittest.TestCase):
    def test_four_spaces_check_accepts_empty_input(self):
        errors, newlines = lint_style.four_spaces_in_second_line([], PATH)
        self.assertEqual((errors, newlines), ([], []))

    def test_nonterminal_simp_check_accepts_empty_input(self):
        errors, newlines = lint_style.nonterminal_simp_check([], PATH)
        self.assertEqual((errors, newlines), ([], []))

    def test_lint_empty_file_exits_cleanly(self):
        with tempfile.TemporaryDirectory() as directory:
            empty = Path(directory) / "Empty.lean"
            empty.write_text("", encoding="utf-8")
            lint_style.new_exceptions = False
            lint_style.lint(empty)
            self.assertFalse(lint_style.new_exceptions)


if __name__ == "__main__":
    unittest.main()
