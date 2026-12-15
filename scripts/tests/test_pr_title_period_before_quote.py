"""A subject period before a closing quote or bracket is still a period."""
import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-pr-title.py"
spec = importlib.util.spec_from_file_location("check_pr_title", SCRIPT)
check_pr_title = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check_pr_title)


class PeriodBeforeQuoteTests(unittest.TestCase):
    def test_period_before_closers_is_flagged(self):
        for title in ('fix(kb): foo."', "fix(kb): 'foo.'",
                      "fix(kb): (foo.)", "fix(kb): [foo.]"):
            self.assertTrue(check_pr_title.problems(title, ["fix"]), title)

    def test_plain_period_still_flagged(self):
        self.assertTrue(check_pr_title.problems("fix(kb): foo.", ["fix"]))

    def test_clean_subjects_stay_quiet(self):
        for title in ('fix(kb): foo"', "fix(kb): (foo)",
                      "fix(kb): foo"):
            self.assertEqual(check_pr_title.problems(title, ["fix"]), [], title)


if __name__ == "__main__":
    unittest.main()
