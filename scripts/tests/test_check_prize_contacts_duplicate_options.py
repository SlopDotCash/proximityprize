"""check_prize_contacts must refuse duplicate/abbreviated --pr.

Plain argparse ``store`` is last-wins, so a repeated ``--pr`` silently
replayed only the second pinned PR and dropped the first; ``--p``
abbreviated ``--pr``.
"""
from pathlib import Path
import subprocess
import sys
import unittest

SCRIPT = (Path(__file__).resolve().parents[1]
          / "integration" / "check_prize_contacts.py")


class DuplicateOptionsTests(unittest.TestCase):
    def run_contacts(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), "repo", *args],
            capture_output=True, text=True, timeout=30)

    def test_duplicate_pr_is_refused(self):
        result = self.run_contacts("--pr", "843", "--pr", "845")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("may only be given once", result.stderr)

    def test_abbreviated_pr_is_refused(self):
        result = self.run_contacts("--p", "843")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("unrecognized arguments", result.stderr)


if __name__ == "__main__":
    unittest.main()
