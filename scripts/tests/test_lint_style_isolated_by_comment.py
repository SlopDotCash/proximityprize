"""A comment cannot excuse an isolated by."""
import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "lint-style.py"
spec = importlib.util.spec_from_file_location("lint_style", SCRIPT)
lint_style = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lint_style)


def errors_for(source):
    lines = list(enumerate(source.splitlines(True), 1))
    return lint_style.isolated_by_dot_semicolon_check(lines, "x.lean")[0]


class IsolatedByCommentTests(unittest.TestCase):
    def test_comment_comma_does_not_excuse(self):
        self.assertEqual(len(errors_for(
            "  have h : True := trivial -- ,\n  by\n    trivial\n")), 1)
        self.assertEqual(len(errors_for(
            "  have h : True := trivial /- , fun x => -/\n  by\n")), 1)

    def test_live_comma_still_excuses(self):
        self.assertEqual(errors_for("  exact ⟨trivial,\n  by\n    trivial\n"), [])
        self.assertEqual(errors_for(
            "  exact foo, fun x =>\n  by\n    trivial\n"), [])

    def test_plain_isolated_by_still_flagged(self):
        self.assertEqual(len(errors_for("  have h : True := trivial\n  by\n")), 1)


if __name__ == "__main__":
    unittest.main()
