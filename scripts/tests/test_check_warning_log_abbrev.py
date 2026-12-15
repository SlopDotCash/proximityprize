"""check-warning-log must refuse abbreviated arguments.

argparse accepts any unambiguous prefix by default, so ``--hel`` printed
the help and exited 0, and ``--path`` silently meant ``--path-prefix``,
instead of failing as unknown arguments. Exact spellings only, matching
the rule sibling scripts use.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-warning-log.py"


class AbbreviatedArgumentTests(unittest.TestCase):
    def test_abbreviated_arguments_are_refused(self):
        for argv in (["--hel"], ["--he"], ["log.txt", "--path", "ArkLib"],
                     ["log.txt", "--lab", "warnings"]):
            with self.subTest(argv=argv), \
                    tempfile.TemporaryDirectory() as directory:
                result = subprocess.run(
                    [sys.executable, str(SCRIPT), *argv],
                    capture_output=True, text=True, cwd=directory)
            self.assertEqual(result.returncode, 2,
                             result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
