"""build_timing_metadata must refuse abbreviated arguments.

argparse accepts any unambiguous prefix by default, so ``--hel`` printed
the help and exited 0 instead of failing as an unknown argument. Exact
spellings only, matching the rule sibling scripts use.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "build_timing_metadata.py"


class AbbreviatedArgumentTests(unittest.TestCase):
    def test_abbreviated_arguments_are_refused(self):
        for argv in (["--hel"], ["--he"], ["--h"]):
            with self.subTest(argv=argv), \
                    tempfile.TemporaryDirectory() as directory:
                result = subprocess.run(
                    [sys.executable, str(SCRIPT), *argv],
                    capture_output=True, text=True, cwd=directory)
            self.assertEqual(result.returncode, 2,
                             result.stdout + result.stderr)

    def test_exact_help_still_works(self):
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(
                [sys.executable, str(SCRIPT), "--help"],
                capture_output=True, text=True, cwd=directory)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
