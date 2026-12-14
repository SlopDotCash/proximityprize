"""A quoted or backticked first subject word still gets title advice."""
import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-pr-title.py"
spec = importlib.util.spec_from_file_location("check_pr_title", SCRIPT)
check_pr_title = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check_pr_title)


class QuotedFirstWordTests(unittest.TestCase):
    def test_quoted_capitalised_word_warns(self):
        for title in ('fix(scripts): "Proof" handling',
                      "fix(scripts): 'Proof' handling",
                      "fix(scripts): `Proof` handling"):
            self.assertEqual(len(check_pr_title.warnings(title)), 1, title)

    def test_quoted_past_tense_word_warns(self):
        self.assertEqual(
            len(check_pr_title.warnings('fix(scripts): "Added" handling')), 2)

    def test_quoted_names_and_lowercase_stay_quiet(self):
        for title in ('fix(scripts): "Poseidon2" handling',
                      "fix(scripts): `FRI` handling",
                      'fix(scripts): "proof" handling'):
            self.assertEqual(check_pr_title.warnings(title), [], title)


if __name__ == "__main__":
    unittest.main()
