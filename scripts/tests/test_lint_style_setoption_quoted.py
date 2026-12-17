"""Forbidden set_option prefixes must be seen through quoting and comments.

`set_option_check` split the line on whitespace and compared the first
dot-component of the second field verbatim, so `set_option «pp».all true`
(the same option name with a quoted component) and
`set_option /-c-/ pp.all true` (a comment is whitespace to Lean's parser)
both escaped ERR_OPT.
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


def errors_for(line):
    errors, _ = lint_style.set_option_check([(1, line)], PATH)
    return errors


class SetOptionQuotedTests(unittest.TestCase):
    def test_quoted_prefix_is_flagged(self):
        self.assertEqual(
            errors_for("set_option «pp».all true in\n"),
            [(lint_style.ERR_OPT, 1, PATH)])

    def test_comment_before_option_is_flagged(self):
        self.assertEqual(
            errors_for("set_option /-c-/ pp.all true in\n"),
            [(lint_style.ERR_OPT, 1, PATH)])
        self.assertEqual(
            errors_for("set_option /- outer /- inner -/ still -/ trace.Meta true\n"),
            [(lint_style.ERR_OPT, 1, PATH)])

    def test_allowed_quoted_option_still_passes(self):
        self.assertEqual(errors_for("set_option «maxHeartbeats» 1000\n"), [])
        self.assertEqual(errors_for("set_option ppx.all true\n"), [])


if __name__ == "__main__":
    unittest.main()
