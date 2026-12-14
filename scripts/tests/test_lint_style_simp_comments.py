"""Comments and blank lines do not make a bare simp terminal."""
import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "lint-style.py"
spec = importlib.util.spec_from_file_location("lint_style", SCRIPT)
lint_style = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lint_style)


def errors_for(*lines):
    rows = [(index + 1, line) for index, line in enumerate(lines)]
    return lint_style.nonterminal_simp_check(rows, "x.lean")[0]


class SimpCommentTests(unittest.TestCase):
    def test_comment_or_blank_before_next_tactic_still_flags(self):
        self.assertEqual(len(errors_for(
            "  simp\n", "  -- note\n", "  exact foo\n")), 1)
        self.assertEqual(len(errors_for(
            "  simp\n", "\n", "  exact foo\n")), 1)

    def test_trailing_comment_still_flags(self):
        self.assertEqual(len(errors_for(
            "  simp -- note\n", "  exact foo\n")), 1)

    def test_terminal_and_flexible_cases_stay_quiet(self):
        self.assertEqual(errors_for("  simp\n", "  -- note\n"), [])
        self.assertEqual(errors_for(
            "  simp\n", "  -- note\n", "  ring\n"), [])
        self.assertEqual(errors_for("  simp\n", "    exact foo\n"), [])


if __name__ == "__main__":
    unittest.main()
