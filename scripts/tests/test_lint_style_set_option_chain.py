"""A forbidden option in a chained `set_option` is still forbidden.

`set_option_check` read only the first option of a line that started
with `set_option`, so a one-line chain whose first option is allowed
hid the forbidden second one:
`set_option maxHeartbeats 0 in set_option pp.all true in ...` passed
ERR_OPT although `pp` is forbidden. Every `set_option` command on the
line names an option; the scan reads each one on the
comment/literal-blanked code, so strings, comments and qualified or
longer names stay silent.
"""
import importlib.util
import sys
from pathlib import Path
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]

with patch.object(sys, "argv", ["lint-style.py"]):
    spec = importlib.util.spec_from_file_location("lint_style", SCRIPTS / "lint-style.py")
    lint_style = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lint_style)

PATH = Path("Probe.lean")


def errors_for(source):
    lines = list(enumerate(source.splitlines(True), 1))
    return lint_style.set_option_check(lines, PATH)[0]


class SetOptionChainTests(unittest.TestCase):
    def test_forbidden_second_option_is_flagged(self):
        for option in ("pp.all", "profiler", "trace.Meta.synthInstance", "«pp».all"):
            with self.subTest(option=option):
                self.assertEqual(
                    errors_for(
                        f"set_option maxHeartbeats 0 in set_option {option} true in\n"
                        "theorem foo : True := trivial\n"),
                    [(lint_style.ERR_OPT, 1, PATH)])

    def test_comment_before_second_command_is_flagged(self):
        self.assertEqual(
            errors_for(
                "set_option maxHeartbeats 0 in /-c-/ set_option pp.all true in\n"
                "theorem foo : True := trivial\n"),
            [(lint_style.ERR_OPT, 1, PATH)])

    def test_both_forbidden_report_once(self):
        self.assertEqual(
            errors_for(
                "set_option pp.all true in set_option profiler true in\n"
                "theorem foo : True := trivial\n"),
            [(lint_style.ERR_OPT, 1, PATH)])

    def test_allowed_chain_still_passes(self):
        self.assertEqual(
            errors_for(
                "set_option maxHeartbeats 0 in set_option maxRecDepth 512 in\n"
                "theorem foo : True := trivial\n"),
            [])
        self.assertEqual(
            errors_for("set_option maxHeartbeats 0 in\ntheorem foo : True := trivial\n"),
            [])

    def test_non_command_spellings_stay_silent(self):
        self.assertEqual(errors_for('def s : String := "set_option pp.all"\n'), [])
        self.assertEqual(errors_for("-- set_option pp.all true\n"), [])
        self.assertEqual(errors_for("/- set_option pp.all true -/\n"), [])
        self.assertEqual(errors_for("def x := Foo.set_option\n"), [])
        self.assertEqual(errors_for("def my_set_option := 1\n"), [])
        self.assertEqual(errors_for("set_optionx pp.all true\n"), [])


if __name__ == "__main__":
    unittest.main()
