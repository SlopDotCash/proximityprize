"""Argument validation for compare_prize.py.

argparse prefix matching silently accepted --hel/--he/--h as --help,
so a truncated flag exited 0 instead of being refused as unrecognized.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/integration/compare_prize.py"


class ComparePrizeArguments(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_abbreviated_long_options_refused(self):
        for args in [("--hel",), ("--he",), ("--h",), (".", "HEAD", "HEAD", "--hel")]:
            with self.subTest(args=args):
                result = self.run_script(*args)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn("unrecognized arguments", result.stderr)
                self.assertNotIn("Traceback", result.stderr)

    def test_help_still_works(self):
        result = self.run_script("--help")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("repository", result.stdout)


if __name__ == "__main__":
    unittest.main()
