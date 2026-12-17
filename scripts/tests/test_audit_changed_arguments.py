"""Regression: audit-changed-modules.py refuses abbreviated options and
non-plain decimal spellings for --jobs/--timeout."""
import subprocess
import sys
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "audit-changed-modules.py"


def run(*args):
    return subprocess.run([sys.executable, str(SCRIPT), *args],
                          capture_output=True, text=True)


class ArgumentSpelling(unittest.TestCase):
    def test_abbreviated_options_refused(self):
        for args in (("HEAD", "--job", "4"), ("HEAD", "--timeou", "5"),
                     ("HEAD", "--lak", ".lake")):
            with self.subTest(args=args):
                result = run(*args)
                self.assertEqual(result.returncode, 2)
                self.assertIn("unrecognized arguments", result.stderr)

    def test_non_plain_positive_spellings_refused(self):
        for args in (("HEAD", "--jobs", "+4"), ("HEAD", "--jobs", "0_4"),
                     ("HEAD", "--timeout", " 5"), ("HEAD", "--jobs", "04")):
            with self.subTest(args=args):
                result = run(*args)
                self.assertEqual(result.returncode, 2)
                self.assertIn("plain decimal", result.stderr)


if __name__ == "__main__":
    unittest.main()
