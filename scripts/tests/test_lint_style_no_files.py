"""lint-style.py with no files must not pass vacuously.

The shell wrappers pipe the selected Lean files through ``xargs``,
which runs the linter once even when the selection is empty; with no
filenames the linter exited 0 having linted nothing, so an empty
selection (wrong tree, canonical set swallowing every file) passed
the style gate.
"""
import subprocess
import sys
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "lint-style.py"


class NoFilesTests(unittest.TestCase):
    def test_no_filenames_is_a_usage_error(self):
        result = subprocess.run([sys.executable, str(SCRIPT)],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 2,
                         result.stdout + result.stderr)

    def test_fix_alone_is_a_usage_error(self):
        result = subprocess.run([sys.executable, str(SCRIPT), "--fix"],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 2,
                         result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
