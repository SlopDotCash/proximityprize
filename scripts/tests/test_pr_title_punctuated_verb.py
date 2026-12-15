"""A punctuated first verb still gets the imperative advice."""
import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-pr-title.py"
spec = importlib.util.spec_from_file_location("check_pr_title", SCRIPT)
check_pr_title = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check_pr_title)


class PunctuatedVerbTests(unittest.TestCase):
    def test_punctuated_verbs_are_advised(self):
        for title in ("fix(scripts): fixed, the parser",
                      "fix(scripts): Fixed: the parser",
                      "feat: Added; a thing",
                      "fix(scripts): removes: the guard"):
            advice = check_pr_title.warnings(title)
            self.assertTrue(
                any("imperative" in item for item in advice), title)

    def test_imperative_subject_stays_quiet(self):
        self.assertEqual(
            check_pr_title.warnings("fix(scripts): fix the parser"), [])


if __name__ == "__main__":
    unittest.main()
