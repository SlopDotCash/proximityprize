"""Abbreviated long options must not silently select a remap mode.

``remap_downstream_imports.py --che`` used to be accepted as ``--check``
(argparse prefix matching), and ``--hel`` printed help, so a mistyped or
truncated flag ran a mode the caller never spelled out. Exact ``--check``
and ``--help`` keep working; abbreviations are usage errors.
"""

from pathlib import Path
import subprocess
import sys
import unittest

SCRIPT = (
    Path(__file__).resolve().parents[1]
    / "integration"
    / "remap_downstream_imports.py"
)


class RemapAbbreviatedArguments(unittest.TestCase):
    def run_script(self, *args: str):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True,
            text=True,
        )

    def test_abbreviated_check_is_refused(self):
        result = self.run_script("--che")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("unrecognized arguments: --che", result.stderr)

    def test_abbreviated_help_is_refused(self):
        result = self.run_script("--hel")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("unrecognized arguments: --hel", result.stderr)

    def test_exact_help_still_works(self):
        result = self.run_script("--help")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("--check", result.stdout)


if __name__ == "__main__":
    unittest.main()
