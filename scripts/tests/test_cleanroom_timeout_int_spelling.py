"""Clean-room audit --timeout reads plain decimal digits only."""

import subprocess
import sys
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
AUDIT = SCRIPTS / "proximity_prize_cleanroom_audit.py"


class TimeoutIntSpelling(unittest.TestCase):
    def run_audit(self, timeout):
        return subprocess.run(
            [sys.executable, str(AUDIT), "--timeout", timeout,
             "--manifest", str(SCRIPTS / "no-such-manifest.txt"),
             "--dry-run"],
            capture_output=True, text=True, timeout=60)

    def test_non_plain_spellings_are_usage_errors(self):
        for bad in ("1_0", "+5", " 5", "٥"):
            with self.subTest(bad=bad):
                result = self.run_audit(bad)
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)

    def test_plain_spelling_still_parses(self):
        # A plain timeout gets past argument parsing and fails on the
        # missing manifest instead (exit 1, not a usage error).
        result = self.run_audit("5")
        self.assertEqual(result.returncode, 1,
                         result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
