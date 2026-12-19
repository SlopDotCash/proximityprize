"""A punctuation-only PR title subject is an empty subject.

`fix: !!!` passed the format check: the subject was non-empty, had no
leading/trailing space and did not end with a period, yet it names no
change at all.
"""
import importlib.util
from pathlib import Path
import sys
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "check-pr-title.py"
spec = importlib.util.spec_from_file_location("check_pr_title", SCRIPT)
check_pr_title = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = check_pr_title
spec.loader.exec_module(check_pr_title)

TYPES = ["feat", "fix", "docs"]


class PunctuationSubjectTests(unittest.TestCase):
    def test_punctuation_only_subject_is_empty(self):
        for title in ("fix: !!!", "fix: ---", "docs: ...", "fix(kb): «»"):
            with self.subTest(title=title):
                self.assertIn("The subject is empty.",
                              check_pr_title.problems(title, TYPES))

    def test_subjects_with_words_or_numbers_still_pass(self):
        for title in ("fix: repair the parser", "fix: handle 404s",
                      "fix: «sorry» is a name"):
            with self.subTest(title=title):
                self.assertEqual(check_pr_title.problems(title, TYPES), [])


if __name__ == "__main__":
    unittest.main()
