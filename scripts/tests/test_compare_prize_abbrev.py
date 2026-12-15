"""compare_prize must refuse an abbreviated --help.

argparse accepts any unambiguous prefix by default, so ``--hel`` printed
the help and exited 0 instead of failing as an unknown argument. Exact
spellings only, matching the rule sibling scripts use.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "integration" / "compare_prize.py"


class AbbreviatedHelpTests(unittest.TestCase):
    def test_abbreviated_help_is_refused(self):
        for spelling in ("--hel", "--he", "--h"):
            with self.subTest(spelling=spelling), \
                    tempfile.TemporaryDirectory() as directory:
                result = subprocess.run(
                    [sys.executable, str(SCRIPT), spelling],
                    capture_output=True, text=True, cwd=directory)
            self.assertEqual(result.returncode, 2,
                             result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
