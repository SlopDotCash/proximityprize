"""Argument validation for the prize-tile replay script.

argparse prefix matching silently accepted --j as --json and --p as
--pr, so a typo'd flag changed the replay instead of being refused.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/integration/check_prize_tiles.py"


class CheckPrizeTilesArguments(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_abbreviated_long_options_refused(self):
        for args in [(".", "--j"), (".", "--p", "768"), (".", "--js"), (".", "--pr", "768", "--j")]:
            with self.subTest(args=args):
                result = self.run_script(*args)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn("unrecognized arguments", result.stderr)
                self.assertNotIn("Traceback", result.stderr)

    def test_help_lists_exact_options(self):
        result = self.run_script("--help")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("--json", result.stdout)
        self.assertIn("--pr", result.stdout)


if __name__ == "__main__":
    unittest.main()
