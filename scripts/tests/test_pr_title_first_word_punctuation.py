"""A punctuated or quoted first subject word still gets title advice.

`warnings` stripped only ASCII quotes and opening brackets from the
first subject word, so `Added,` / `(Added)` kept a trailing mark the
past-tense set never matches, and `\u00abAdded\u00bb` / \u201cProof\u201d kept their
guillemets / curly quotes, hiding the capital as well. The same first
words in bare spelling warn; the punctuation around them must not
silence the advice.
"""
import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-pr-title.py"
spec = importlib.util.spec_from_file_location("check_pr_title_punct", SCRIPT)
check_pr_title = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check_pr_title)


class PunctuatedFirstWordTests(unittest.TestCase):
    def test_punctuated_past_tense_word_warns(self):
        for title in ("fix(scripts): Added, a bound",
                      "fix(scripts): (Added) a bound",
                      "fix(scripts): \u00abAdded\u00bb a bound",
                      "fix(scripts): added: a bound"):
            with self.subTest(title=title):
                self.assertTrue(check_pr_title.warnings(title))

    def test_quoted_capitalised_word_warns(self):
        for title in ("fix(scripts): \u201cProof\u201d handling",
                      "fix(scripts): \u00abProof\u00bb handling"):
            with self.subTest(title=title):
                self.assertEqual(len(check_pr_title.warnings(title)), 1)

    def test_names_and_lowercase_stay_quiet(self):
        for title in ("fix(scripts): \u00abPoseidon2\u00bb handling",
                      "fix(scripts): \u201cFRI\u201d handling",
                      "fix(scripts): proof, handling"):
            with self.subTest(title=title):
                self.assertEqual(check_pr_title.warnings(title), [])


if __name__ == "__main__":
    unittest.main()
