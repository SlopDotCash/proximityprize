"""A binder default does not excuse the second-line indent check."""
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


class BinderDefaultIndentTests(unittest.TestCase):
    def test_binder_default_is_checked(self):
        for first in ("theorem foo (x : Nat := 5) :\n",
                      "def foo {x : Nat := 5} :\n",
                      'theorem foo : "a := b" = s →\n'):
            self.assertEqual(len(errors_for(first, "  True\n")), 1, first)

    def test_correct_indent_stays_quiet(self):
        self.assertEqual(
            errors_for("theorem foo (x : Nat := 5) :\n", "    True\n"), [])

    def test_real_definition_stays_quiet(self):
        self.assertEqual(errors_for("theorem foo : True := by\n", "  trivial\n"), [])
        self.assertEqual(errors_for("def foo (x : Nat := 5) : Nat :=\n", "  x\n"), [])


if __name__ == "__main__":
    unittest.main()
