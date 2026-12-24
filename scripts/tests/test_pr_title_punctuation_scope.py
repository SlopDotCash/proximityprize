"""A pull request title scope starts with a letter or digit.

The scope pattern accepted any non-space, non-parenthesis text, so
``fix(!): ...``, ``fix(.): ...`` and ``fix(-scripts): ...`` all
passed the format check although none of them names an area, and the
``!`` inside the parentheses is not the breaking-change marker (that
belongs after them, as in ``fix(scripts)!: ...``).
"""
import importlib.util
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location(
    "check_pr_title_scope_punctuation",
    Path(__file__).resolve().parents[1] / "check-pr-title.py")
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


class PunctuationScopeTests(unittest.TestCase):
    types = ["feat", "fix", "docs"]

    def test_punctuation_led_scope_is_invalid(self):
        for title in ("fix(!): add a bound",
                      "fix(.): add a bound",
                      "fix(-scripts): add a bound",
                      "fix(/scripts): add a bound",
                      "fix(:scripts): add a bound"):
            with self.subTest(title=title):
                self.assertNotEqual(checker.problems(title, self.types), [])

    def test_named_scopes_stay_valid(self):
        for title in ("fix(scripts): add a bound",
                      "feat(proximityGens): add a bound",
                      "fix(scripts)!: add a bound",
                      "fix(lean4): add a bound",
                      "fix(a-b): add a bound",
                      "docs: refresh the roadmap"):
            with self.subTest(title=title):
                self.assertEqual(checker.problems(title, self.types), [])


if __name__ == "__main__":
    unittest.main()
