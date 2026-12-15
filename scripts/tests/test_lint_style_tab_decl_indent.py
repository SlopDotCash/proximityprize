"""Tab-spelled declarations get the second-line indent check."""
import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "lint-style.py"
spec = importlib.util.spec_from_file_location("lint_style", SCRIPT)
lint_style = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lint_style)


def errors_for(first, second):
    return lint_style.four_spaces_in_second_line(
        [(1, first), (2, second)], "x.lean")[0]


class TabDeclIndentTests(unittest.TestCase):
    def test_tab_spellings_are_checked(self):
        for first in ("theorem\tfoo :\n", "protected\ttheorem foo :\n",
                      "protected theorem\tfoo :\n", "def\tfoo :\n",
                      "lemma\tfoo :\n"):
            self.assertEqual(len(errors_for(first, "  True\n")), 1, first)

    def test_correct_indent_stays_quiet(self):
        self.assertEqual(errors_for("theorem\tfoo :\n", "    True\n"), [])
        self.assertEqual(errors_for("theorem foo :\n", "    True\n"), [])

    def test_definition_and_comment_stay_quiet(self):
        self.assertEqual(errors_for("theorem\tfoo := by\n", "  trivial\n"), [])
        self.assertEqual(errors_for("-- theorem\tfoo :\n", "  True\n"), [])


if __name__ == "__main__":
    unittest.main()
