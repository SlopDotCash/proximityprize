"""An isolated `by` on the first line must not read the file's last line.

`isolated_by_dot_semicolon_check` excuses a hanging `by` when the previous
line ends with a comma (tuple/anonymous-constructor arguments). It looked
the previous line up as `lines[line_nr - 2]`, so for a `by` on line 1 the
index wrapped around to `lines[-1]` — the file's LAST line — and a trailing
comma there wrongly excused the `by`. There is no previous line on line 1,
so the excuse can never apply there.
"""
import importlib.util
import sys
from pathlib import Path
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]

# lint-style.py runs its CLI loop at import time, so load it with an empty argv.
with patch.object(sys, "argv", ["lint-style.py"]):
    spec = importlib.util.spec_from_file_location("lint_style", SCRIPTS / "lint-style.py")
    lint_style = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lint_style)

PATH = Path("Probe.lean")


def errors_for(lines: list[str]):
    errors, _ = lint_style.isolated_by_dot_semicolon_check(
        list(enumerate(lines, 1)), PATH)
    return errors


class IsolatedByFirstLineTests(unittest.TestCase):
    def test_by_on_first_line_is_flagged_when_last_line_ends_with_comma(self):
        self.assertEqual(
            [(lint_style.ERR_IBY, 1, PATH)],
            errors_for(["by\n", "  exact trivial\n", "foo bar,\n"]))

    def test_by_on_first_line_is_flagged_otherwise(self):
        self.assertEqual(
            [(lint_style.ERR_IBY, 1, PATH)],
            errors_for(["by\n", "  exact trivial\n", "foo bar\n"]))

    def test_by_after_comma_line_stays_excused(self):
        self.assertEqual(
            [],
            errors_for(["foo bar,\n", "by\n", "  exact trivial\n"]))


if __name__ == "__main__":
    unittest.main()
