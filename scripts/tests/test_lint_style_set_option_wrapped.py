"""A forbidden option wrapped onto the next line is still forbidden."""
import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "lint-style.py"
spec = importlib.util.spec_from_file_location("lint_style", SCRIPT)
lint_style = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lint_style)


def errors_for(source):
    lines = list(enumerate(source.splitlines(True), 1))
    return lint_style.set_option_check(lines, "x.lean")[0]


class SetOptionWrappedTests(unittest.TestCase):
    def test_wrapped_forbidden_option_is_flagged(self):
        self.assertEqual(len(errors_for(
            "set_option\n  pp.all true in\ntheorem foo : True := trivial\n")), 1)
        self.assertEqual(len(errors_for(
            "set_option -- note\n  profiler true in\n"
            "theorem foo : True := trivial\n")), 1)

    def test_option_after_multiline_comment_is_flagged(self):
        self.assertEqual(len(errors_for(
            "set_option /- note\nmore -/ trace.Meta.synthInstance true in\n"
            "theorem foo : True := trivial\n")), 1)
        self.assertEqual(len(errors_for(
            "set_option\n  «pp».all true in\n"
            "theorem foo : True := trivial\n")), 1)

    def test_allowed_and_bare_set_option_pass(self):
        self.assertEqual(errors_for(
            "set_option\n  maxHeartbeats 0 in\n"
            "theorem foo : True := trivial\n"), [])
        self.assertEqual(errors_for("set_option\n"), [])
        self.assertEqual(len(errors_for("set_option pp.all true in\n")), 1)


if __name__ == "__main__":
    unittest.main()
