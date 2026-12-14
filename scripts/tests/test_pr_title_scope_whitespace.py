"""A pull request title scope holds no whitespace.

The format is ``<type>(<optional-scope>): <subject>`` and every scope
in use is one word (``kb``, ``proximityGens``). The checker required
only that the scope not start with whitespace, so ``fix(kb ): ...``,
``fix(my scope): ...`` and a scope split by a tab or newline all
passed the format check although none of them is that format.
"""
import importlib.util
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location(
    "check_pr_title_scope",
    Path(__file__).resolve().parents[1] / "check-pr-title.py")
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


class ScopeWhitespaceTests(unittest.TestCase):
    types = ["feat", "fix", "docs"]

    def test_whitespace_in_scope_is_invalid(self):
        for title in ("fix(kb ): add a bound",
                      "fix(my scope): add a bound",
                      "fix(kb\tscripts): add a bound",
                      "fix(kb\nscripts): add a bound"):
            with self.subTest(title=title):
                self.assertNotEqual(checker.problems(title, self.types), [])

    def test_one_word_scopes_stay_valid(self):
        for title in ("fix(kb): add a bound",
                      "feat(proximityGens): add a bound",
                      "fix(scripts)!: add a bound",
                      "docs: refresh the roadmap"):
            with self.subTest(title=title):
                self.assertEqual(checker.problems(title, self.types), [])


if __name__ == "__main__":
    unittest.main()
