"""Tabs before a focusing dot or semicolon are style errors too."""
import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "lint-style.py"
spec = importlib.util.spec_from_file_location("lint_style", SCRIPT)
lint_style = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lint_style)


def check(source):
    lines = list(enumerate(source.splitlines(True), 1))
    return lint_style.isolated_by_dot_semicolon_check(lines, "x.lean")


class TabDotSemicolonTests(unittest.TestCase):
    def test_tab_after_focusing_dot_is_flagged_and_fixed(self):
        errors, newlines = check("  .\ttrivial\n")
        self.assertEqual(len(errors), 1)
        self.assertEqual(newlines, [(1, "  ·\ttrivial\n")])

    def test_tab_before_semicolon_is_flagged_and_fixed(self):
        errors, newlines = check("  trivial\t; trivial\n")
        self.assertEqual(len(errors), 1)
        self.assertEqual(newlines, [(1, "  trivial; trivial\n")])
        errors, newlines = check("  trivial \t ; trivial\n")
        self.assertEqual(len(errors), 1)
        self.assertEqual(newlines, [(1, "  trivial; trivial\n")])

    def test_space_forms_and_clean_lines_unchanged(self):
        self.assertEqual(len(check("  . trivial\n")[0]), 1)
        self.assertEqual(len(check("  trivial ; trivial\n")[0]), 1)
        self.assertEqual(check("  · trivial\n  trivial; trivial\n")[0], [])
        self.assertEqual(check('  have s := " ;"\n')[0], [])


if __name__ == "__main__":
    unittest.main()
